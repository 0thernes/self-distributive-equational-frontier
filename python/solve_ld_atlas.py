# SPDX-License-Identifier: Apache-2.0
"""Complete Chiral Order-<=3 Left Self-Distributive (LD) Equational Atlas Solver.

Enumerates all 410 canonical chiral binary magma equations of order <= 3
(total occurrences of the binary operation <= 3, no op-reversal symmetry since
LD is chiral), discovers separating finite & infinite shelves (exhaustive n<=3,
algebraic families, Laver tables, conjugation quandles, direct products, and
CaDiCaL SAT for n=4..8), and synthesizes exact proof-producing congruence-closure
equational proofs modulo LD: x ▷ (y ▷ z) = (x ▷ y) ▷ (x ▷ z).
"""

from __future__ import annotations

import json
import os
import subprocess
import tempfile
import time
from itertools import product
from pathlib import Path
from typing import Any

CADICAL = Path(r"C:\Users\Alexa\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe")
ROOT = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\self-distributive-equational-frontier")


# ---------------------------------------------------------------------------
# 1. Exact Canonical Chiral Order-<=3 Equation Enumeration (410 equations)
# ---------------------------------------------------------------------------

def gen_trees(n_ops: int) -> list[Any]:
    if n_ops == 0:
        return [None]
    res = []
    for left in range(n_ops):
        for lt in gen_trees(left):
            for rt in gen_trees(n_ops - 1 - left):
                res.append((lt, rt))
    return res


def assign_vars(tree: Any, var_seq: tuple[int, ...], idx: int = 0) -> tuple[Any, int]:
    if tree is None:
        return var_seq[idx], idx + 1
    l, idx = assign_vars(tree[0], var_seq, idx)
    r, idx = assign_vars(tree[1], var_seq, idx)
    return (l, r), idx


def canonical_var_seqs(n_leaves: int) -> list[tuple[int, ...]]:
    res: list[tuple[int, ...]] = []
    def bt(seq: list[int], max_v: int) -> None:
        if len(seq) == n_leaves:
            res.append(tuple(seq))
            return
        for v in range(max_v + 2):
            bt(seq + [v], max(max_v, v))
    bt([], -1)
    return res


def tree_key(t: Any) -> tuple:
    return (0, t) if isinstance(t, int) else (1, tree_key(t[0]), tree_key(t[1]))


def canon_pair(t1: Any, t2: Any) -> tuple[Any, Any]:
    def norm(a: Any, b: Any) -> tuple[Any, Any]:
        m: dict[int, int] = {}
        def rel(t: Any) -> Any:
            if isinstance(t, int):
                if t not in m:
                    m[t] = len(m)
                return m[t]
            return (rel(t[0]), rel(t[1]))
        return (rel(a), rel(b))
    p1 = norm(t1, t2)
    p2 = norm(t2, t1)
    return p1 if (tree_key(p1[0]), tree_key(p1[1])) <= (tree_key(p2[0]), tree_key(p2[1])) else p2


def max_var(t: Any) -> int:
    return t if isinstance(t, int) else max(max_var(t[0]), max_var(t[1]))


def term_vars(t: Any) -> set[int]:
    return {t} if isinstance(t, int) else (term_vars(t[0]) | term_vars(t[1]))


def fmt_term(t: Any) -> str:
    names = "xyzwuv"
    if isinstance(t, int):
        return names[t]
    return f"({fmt_term(t[0])} ▷ {fmt_term(t[1])})"


def enumerate_chiral_order3() -> list[dict[str, Any]]:
    eqs: list[dict[str, Any]] = []
    seen: set[tuple[Any, Any]] = set()
    # E0: tautology x = x
    seen.add((0, 0))
    eqs.append({"id": 0, "order": 0, "lhs": 0, "rhs": 0, "nvars": 1, "str": "x = x"})
    for total_ops in range(0, 4):
        for l_ops in range(total_ops + 1):
            r_ops = total_ops - l_ops
            for lt in gen_trees(l_ops):
                for rt in gen_trees(r_ops):
                    for vs in canonical_var_seqs(total_ops + 2):
                        t1, idx = assign_vars(lt, vs, 0)
                        t2, _ = assign_vars(rt, vs, idx)
                        c = canon_pair(t1, t2)
                        if c[0] != c[1] and c not in seen:
                            seen.add(c)
                            nv = max(max_var(c[0]), max_var(c[1])) + 1
                            eqs.append({
                                "id": len(eqs),
                                "order": total_ops,
                                "lhs": c[0],
                                "rhs": c[1],
                                "nvars": nv,
                                "str": f"{fmt_term(c[0])} = {fmt_term(c[1])}",
                            })
    return eqs


# ---------------------------------------------------------------------------
# 2. Fast Finite Shelf Evaluation & Seed Model Corpus
# ---------------------------------------------------------------------------

def is_shelf(T: list[list[int]]) -> bool:
    n = len(T)
    for x in range(n):
        Tx = T[x]
        for y in range(n):
            Ty = T[y]
            Txy = T[Tx[y]]
            for z in range(n):
                if Tx[Ty[z]] != Txy[Tx[z]]:
                    return False
    return True


def compile_term(t: Any):
    if isinstance(t, int):
        i = t
        return lambda env, T: env[i]
    lf = compile_term(t[0])
    rf = compile_term(t[1])
    return lambda env, T: T[lf(env, T)][rf(env, T)]


def eval_term(t: Any, env: tuple[int, ...], T: list[list[int]]) -> int:
    if isinstance(t, int):
        return env[t]
    return T[eval_term(t[0], env, T)][eval_term(t[1], env, T)]


def find_counterexample_env(lhs: Any, rhs: Any, nvars: int, T: list[list[int]]) -> tuple[int, ...] | None:
    n = len(T)
    for env in product(range(n), repeat=nvars):
        if eval_term(lhs, env, T) != eval_term(rhs, env, T):
            return env
    return None


def compute_model_mask(T: list[list[int]], eqs: list[dict[str, Any]], compiled: list[tuple[Any, Any, int]]) -> int:
    n = len(T)
    mask = 0
    # Cache envs up to n^k <= 4096; for larger, iterate directly (early exit!)
    env_cache: dict[int, list[tuple[int, ...]]] = {}
    for k in range(1, 6):
        if n ** k <= 4096:
            env_cache[k] = list(product(range(n), repeat=k))
    for i, (lf, rf, nv) in enumerate(compiled):
        it = env_cache[nv] if nv in env_cache else product(range(n), repeat=nv)
        ok = True
        for env in it:
            if lf(env, T) != rf(env, T):
                ok = False
                break
        if ok:
            mask |= (1 << i)
    return mask


def all_shelves_exact(n: int) -> list[list[list[int]]]:
    out = []
    for flat in product(range(n), repeat=n * n):
        T = [list(flat[i * n:(i + 1) * n]) for i in range(n)]
        if is_shelf(T):
            out.append(T)
    return out


def laver_table(k: int) -> list[list[int]]:
    n = 1 << k
    T = [[0] * n for _ in range(n)]
    for y in range(n):
        T[n - 1][y] = y
    for x in range(n - 2, -1, -1):
        T[x][0] = x + 1
        for y in range(n - 1):
            T[x][y + 1] = T[T[x][y]][x + 1]
    return T


def collect_seed_shelves() -> list[tuple[str, list[list[int]]]]:
    models: list[tuple[str, list[list[int]]]] = []
    for n in [1, 2, 3]:
        for idx, T in enumerate(all_shelves_exact(n)):
            models.append((f"exact_n{n}_{idx}", T))
    models.append(("laver_A2", laver_table(2)))
    models.append(("laver_A3", laver_table(3)))
    # Tetrahedral quandle (order 4)
    models.append(("tetra_Q4", [[0, 2, 3, 1], [3, 1, 0, 2], [1, 3, 2, 0], [2, 0, 1, 3]]))
    # S3 conjugation quandle (order 6)
    from itertools import permutations
    perms = list(permutations(range(3)))
    def pmul(a, b): return tuple(a[b[i]] for i in range(3))
    def pinv(a):
        r = [0] * 3
        for i, v in enumerate(a): r[v] = i
        return tuple(r)
    pidx = {p: i for i, p in enumerate(perms)}
    models.append(("conj_S3", [[pidx[pmul(pmul(a, b), pinv(a))] for b in perms] for a in perms]))
    # Affine shelves m = 4..8
    for m in [4, 5, 6, 7, 8]:
        for a in range(m):
            for b in range(m):
                if (b * (a + b - 1)) % m != 0:
                    continue
                for c in range(m):
                    if (b * c) % m != 0:
                        continue
                    models.append((f"aff_m{m}_a{a}_b{b}_c{c}", [[(a * y + b * x + c) % m for y in range(m)] for x in range(m)]))
    # Unary right-map shelves x |> y = f(y) for n=4, 5 (all structural shapes)
    for f in [
        [1, 2, 3, 0], [1, 2, 3, 3], [1, 2, 2, 3], [1, 0, 3, 3], [1, 2, 1, 3],
        [1, 2, 0, 3], [1, 2, 0, 2], [1, 1, 3, 3], [0, 0, 1, 2], [0, 0, 0, 2],
        [1, 2, 3, 4, 0], [1, 2, 3, 4, 4], [1, 2, 3, 1, 4], [1, 2, 0, 4, 3],
    ]:
        n = len(f)
        models.append((f"unary_n{n}_{''.join(map(str,f))}", [[f[y] for y in range(n)] for _ in range(n)]))
    return models


# ---------------------------------------------------------------------------
# 3. CaDiCaL SAT Finite Shelf Countermodel Finder: IsShelf(n) ∧ E_i ∧ ¬E_j
# ---------------------------------------------------------------------------

def sat_find_shelf_countermodel(
    n: int,
    eq_i: dict[str, Any],
    eq_j: dict[str, Any],
    timeout_s: float = 2.0,
) -> list[list[int]] | None:
    """Use CaDiCaL to find an n-element shelf satisfying eq_i and violating eq_j."""
    clauses: list[list[int]] = []
    # Variable numbering: v(x, y, z) = 1 + (x * n + y) * n + z  for T[x][y] = z
    def v(x: int, y: int, z: int) -> int:
        return 1 + (x * n + y) * n + z

    next_var = n * n * n + 1

    # Exactly-one z for each (x, y)
    for x in range(n):
        for y in range(n):
            clauses.append([v(x, y, z) for z in range(n)])
            for z1 in range(n):
                for z2 in range(z1 + 1, n):
                    clauses.append([-v(x, y, z1), -v(x, y, z2)])

    # Helper to encode term equality under concrete assignment `env`
    # Returns list of n vars representing value of term t
    memo_term: dict[tuple[Any, tuple[int, ...]], list[int]] = {}

    def encode_term(t: Any, env: tuple[int, ...]) -> list[int]:
        nonlocal next_var
        key = (t, env)
        if key in memo_term:
            return memo_term[key]
        if isinstance(t, int):
            val = env[t]
            # Use constant indicator via fresh or direct? Return special marker?
            # Simpler: handle directly in callers; create singleton indicator list with -1 for constant!
            res = [-1 if k != val else 0 for k in range(n)]  # 0 means ALWAYS TRUE, -1 means ALWAYS FALSE
            memo_term[key] = res
            return res
        L = encode_term(t[0], env)
        R = encode_term(t[1], env)
        # If both L and R are constants:
        if 0 in L and 0 in R:
            lv = L.index(0)
            rv = R.index(0)
            res = [v(lv, rv, z) for z in range(n)]
            memo_term[key] = res
            return res
        # Allocate n fresh vars for output
        out = [next_var + k for k in range(n)]
        next_var += n
        # Exactly one out
        clauses.append(out[:])
        for a in range(n):
            for b in range(a + 1, n):
                clauses.append([-out[a], -out[b]])
        # Link: L=lv ∧ R=rv ∧ T[lv,rv]=z -> out=z
        l_cands = [L.index(0)] if 0 in L else list(range(n))
        r_cands = [R.index(0)] if 0 in R else list(range(n))
        for lv in l_cands:
            for rv in r_cands:
                prem = []
                if L[lv] > 0:
                    prem.append(-L[lv])
                if R[rv] > 0:
                    prem.append(-R[rv])
                for z in range(n):
                    clauses.append(prem + [-v(lv, rv, z), out[z]])
        memo_term[key] = out
        return out

    def assert_eq_holds(lhs: Any, rhs: Any, env: tuple[int, ...]) -> None:
        L = encode_term(lhs, env)
        R = encode_term(rhs, env)
        if 0 in L and 0 in R:
            if L.index(0) != R.index(0):
                clauses.append([])  # UNSAT
            return
        if 0 in L:
            z = L.index(0)
            clauses.append([R[z]])
            return
        if 0 in R:
            z = R.index(0)
            clauses.append([L[z]])
            return
        for z in range(n):
            clauses.append([-L[z], R[z]])
            clauses.append([L[z], -R[z]])

    # Encode LD: x |> (y |> z) = (x |> y) |> (x |> z)
    ld_lhs = (0, (1, 2))
    ld_rhs = ((0, 1), (0, 2))
    for x in range(n):
        for y in range(n):
            for z in range(n):
                # Direct compact encoding: for all u, w, a, b:
                # T[y,z]=u ∧ T[x,y]=a ∧ T[x,z]=b ∧ T[x,u]=w -> T[a,b]=w
                # Better: introduce aux vars via encode_term (shares subterms!)
                assert_eq_holds(ld_lhs, ld_rhs, (x, y, z))

    # Encode E_i universally
    li, ri, nvi = eq_i["lhs"], eq_i["rhs"], eq_i["nvars"]
    for env in product(range(n), repeat=nvi):
        assert_eq_holds(li, ri, env)

    # Encode ¬E_j on ONE canonical witness assignment (symmetry breaking on elements 0..nvj-1!)
    # Wait: by isomorphism symmetry of {0..n-1}, if ∃ env violating E_j, we can restrict env to canonical restricted-growth patterns!
    lj, rj, nvj = eq_j["lhs"], eq_j["rhs"], eq_j["nvars"]
    # Wait: we can't fix a single pattern because the pattern might require two vars equal or distinct!
    # Instead, take disjunction over canonical RG patterns of length nvj with values < n!
    rg_envs = [seq for seq in canonical_var_seqs(nvj) if max(seq) < n]
    witness_lits = []
    for env in rg_envs:
        L = encode_term(lj, env)
        R = encode_term(rj, env)
        # witness w_env is true -> L != R
        if 0 in L and 0 in R:
            if L.index(0) != R.index(0):
                # Automatically violated!
                witness_lits = None
                break
            else:
                continue
        w = next_var
        next_var += 1
        witness_lits.append(w)
        if 0 in L:
            z = L.index(0)
            clauses.append([-w, -R[z]])
        elif 0 in R:
            z = R.index(0)
            clauses.append([-w, -L[z]])
        else:
            for z in range(n):
                clauses.append([-w, -L[z], -R[z]])
    if witness_lits is not None:
        if not witness_lits:
            return None
        clauses.append(witness_lits)

    # Write DIMACS to temp file and run cadical
    with tempfile.NamedTemporaryFile("w", suffix=".cnf", delete=False, encoding="ascii") as tf:
        cnf_path = tf.name
        tf.write(f"p cnf {next_var - 1} {len(clauses)}\n")
        for cl in clauses:
            tf.write(" ".join(map(str, cl)) + " 0\n")
    try:
        proc = subprocess.run(
            [str(CADICAL), "-q", cnf_path],
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        return None
    finally:
        try:
            os.remove(cnf_path)
        except OSError:
            pass

    if proc.returncode != 10:  # 10 = SAT, 20 = UNSAT
        return None

    pos = set()
    for line in proc.stdout.splitlines():
        if line.startswith("v "):
            for tok in line[2:].split():
                lit = int(tok)
                if lit > 0:
                    pos.add(lit)
    T = [[0] * n for _ in range(n)]
    for x in range(n):
        for y in range(n):
            for z in range(n):
                if v(x, y, z) in pos:
                    T[x][y] = z
                    break
    assert is_shelf(T)
    return T


# ---------------------------------------------------------------------------
# 4. Proof-Producing Congruence Closure Modulo LD (Equational Prover)
# ---------------------------------------------------------------------------

def subst_term(t: Any, env: dict[int, Any]) -> Any:
    if isinstance(t, int):
        return env[t]
    return (subst_term(t[0], env), subst_term(t[1], env))


def term_size(t: Any) -> int:
    return 1 if isinstance(t, int) else 1 + term_size(t[0]) + term_size(t[1])


class ProofEGraph:
    """Proof-producing congruence closure for binary magma + LD + 1 axiom E_i."""

    def __init__(self) -> None:
        self.parent: dict[Any, Any] = {}
        self.edge: dict[Any, tuple[Any, Any]] = {}  # node -> (target, proof_reason)
        self.terms: list[Any] = []
        self.term_set: set[Any] = set()
        self.op_index: dict[tuple[Any, Any], Any] = {}

    def add_term(self, t: Any) -> Any:
        if t in self.term_set:
            return t
        if not isinstance(t, int):
            self.add_term(t[0])
            self.add_term(t[1])
        self.term_set.add(t)
        self.terms.append(t)
        self.parent[t] = t
        return t

    def find(self, x: Any) -> Any:
        while self.parent[x] != x:
            x = self.parent[x]
        return x

    def union(self, a: Any, b: Any, reason: Any) -> bool:
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        # Re-root tree of a so a becomes root, then point a -> b with reason!
        # Keep proof forest acyclic and exact!
        path = []
        cur = a
        while self.parent[cur] != cur:
            path.append(cur)
            cur = self.parent[cur]
        # Reverse edges along path
        for node in reversed(path):
            p = self.parent[node]
            _, r = self.edge[node]
            self.parent[p] = node
            self.edge[p] = (node, ("symm", r))
        self.parent[a] = b
        self.edge[a] = (b, reason)
        return True

    def explain(self, a: Any, b: Any) -> list[tuple[Any, Any, Any]] | None:
        """Return list of oriented steps (u, v, reason) from a to b."""
        if self.find(a) != self.find(b):
            return None
        # Path from a to root
        pa: list[tuple[Any, Any, Any]] = []
        cur = a
        seen_a: dict[Any, int] = {a: 0}
        while self.parent[cur] != cur:
            nxt, r = self.edge[cur]
            pa.append((cur, nxt, r))
            cur = nxt
            seen_a[cur] = len(pa)
        # Path from b to LCA in seen_a
        pb: list[tuple[Any, Any, Any]] = []
        cur = b
        while cur not in seen_a:
            nxt, r = self.edge[cur]
            pb.append((nxt, cur, ("symm", r)))
            cur = nxt
        lca_idx = seen_a[cur]
        return pa[:lca_idx] + list(reversed(pb))


def prove_implication_cc(
    eq_i: dict[str, Any],
    eq_j: dict[str, Any],
    max_terms: int = 350,
    max_rounds: int = 6,
) -> list[tuple[Any, Any, Any]] | None:
    """Attempt to prove LD + E_i => E_j via proof-producing congruence closure."""
    eg = ProofEGraph()
    lj, rj = eq_j["lhs"], eq_j["rhs"]
    li, ri, nvi = eq_i["lhs"], eq_i["rhs"], eq_i["nvars"]
    eg.add_term(lj)
    eg.add_term(rj)
    for v in range(max(eq_j["nvars"], 2)):
        eg.add_term(v)

    if eg.find(lj) == eg.find(rj):
        return []

    def close_congruence() -> bool:
        changed = False
        while True:
            step = False
            table: dict[tuple[Any, Any], Any] = {}
            for t in eg.terms:
                if isinstance(t, int):
                    continue
                key = (eg.find(t[0]), eg.find(t[1]))
                if key in table:
                    other = table[key]
                    if eg.find(t) != eg.find(other):
                        eg.union(t, other, ("cong", t, other))
                        step = True
                        changed = True
                else:
                    table[key] = t
            if not step:
                break
        return changed

    for rnd in range(max_rounds):
        close_congruence()
        if eg.find(lj) == eg.find(rj):
            return eg.explain(lj, rj)

        # Pick canonical class representatives (smallest term per class!)
        rep_by_root: dict[Any, Any] = {}
        for t in eg.terms:
            r = eg.find(t)
            if r not in rep_by_root or term_size(t) < term_size(rep_by_root[r]):
                rep_by_root[r] = t
        reps = sorted(rep_by_root.values(), key=term_size)

        # Prioritize smaller reps for instantiations
        # 1. Apply E_i to tuples of reps
        # Choose max_reps based on arity nvi so product size stays <= ~400
        cap = {1: 40, 2: 18, 3: 8, 4: 4, 5: 3}.get(nvi, 3)
        sub_reps = reps[:cap]
        new_unions = 0
        for tup in product(sub_reps, repeat=nvi):
            env = {k: tup[k] for k in range(nvi)}
            a = subst_term(li, env)
            b = subst_term(ri, env)
            if len(eg.terms) < max_terms or (a in eg.term_set and b in eg.term_set):
                if term_size(a) <= 7 and term_size(b) <= 7:
                    eg.add_term(a)
                    eg.add_term(b)
                    if eg.union(a, b, ("ax", env)):
                        new_unions += 1
                        if eg.find(lj) == eg.find(rj):
                            return eg.explain(lj, rj)
        # 2. Apply LD: x |> (y |> z) = (x |> y) |> (x |> z)
        # Pattern-match existing terms x |> (y |> z) and (x |> y) |> (x |> z), plus small reps
        ld_reps = reps[:6]
        for x in ld_reps:
            for y in ld_reps:
                for z in ld_reps:
                    a = (x, (y, z))
                    b = ((x, y), (x, z))
                    if len(eg.terms) < max_terms or (a in eg.term_set or b in eg.term_set):
                        if term_size(a) <= 7 and term_size(b) <= 8:
                            eg.add_term(a)
                            eg.add_term(b)
                            if eg.union(a, b, ("ld", x, y, z)):
                                new_unions += 1
                                if eg.find(lj) == eg.find(rj):
                                    return eg.explain(lj, rj)
        # Also trigger LD directly on existing composite terms in eg.terms!
        snapshot = list(eg.terms)
        for t in snapshot:
            if not isinstance(t, int) and not isinstance(t[1], int):
                x, (y, z) = t[0], t[1]
                b = ((x, y), (x, z))
                if len(eg.terms) < max_terms and term_size(b) <= 8:
                    eg.add_term(b)
                    if eg.union(t, b, ("ld", x, y, z)):
                        new_unions += 1
        # Expand products of smallest reps if room
        if len(eg.terms) < max_terms:
            for x in reps[:8]:
                for y in reps[:8]:
                    if len(eg.terms) >= max_terms:
                        break
                    eg.add_term((x, y))
        if new_unions == 0 and rnd >= 2:
            # Try one round with larger cap if stuck
            pass
    close_congruence()
    if eg.find(lj) == eg.find(rj):
        return eg.explain(lj, rj)
    return None


def main() -> None:
    t0 = time.time()
    eqs = enumerate_chiral_order3()
    N = len(eqs)
    print(f"[1] Enumerated {N} canonical chiral order-<=3 equations ({N*N:,} ordered pairs).")
    compiled = [(compile_term(e["lhs"]), compile_term(e["rhs"]), e["nvars"]) for e in eqs]

    # Seed models
    seeds = collect_seed_shelves()
    unique_models: dict[int, tuple[str, list[list[int]]]] = {}
    for name, T in seeds:
        m = compute_model_mask(T, eqs, compiled)
        if m not in unique_models:
            unique_models[m] = (name, T)
    # Direct products of size-2 reps
    s2 = [T for _, T in unique_models.values() if len(T) == 2]
    for idx_a, A in enumerate(s2):
        for idx_b, B in enumerate(s2):
            T = [[A[x // 2][y // 2] * 2 + B[x % 2][y % 2] for y in range(4)] for x in range(4)]
            m = compute_model_mask(T, eqs, compiled)
            if m not in unique_models:
                unique_models[m] = (f"prod2_{idx_a}_{idx_b}", T)
    print(f"[2] Seed finite shelf models: {len(unique_models)} unique theories ({time.time()-t0:.1f}s).")

    # Build candidate matrix: known_false[i][j] = model_mask, known_true[i][j] = True
    # Track equivalence classes of equations by model signatures
    def get_classes():
        masks = list(unique_models.keys())
        cls_map: dict[tuple[int, ...], list[int]] = {}
        for i in range(N):
            sig = tuple((m >> i) & 1 for m in masks)
            cls_map.setdefault(sig, []).append(i)
        return list(cls_map.values()), masks

    # Round A: Try proving equivalences inside classes & Hasse edges, and SAT-refuting failures!
    proved: dict[tuple[int, int], Any] = {(i, i): [] for i in range(N)}
    # Transitive closure helper
    adj_true = [set([i]) for i in range(N)]

    def add_true(i: int, j: int, proof: Any) -> None:
        if j in adj_true[i]:
            return
        proved[(i, j)] = proof
        # Propagate transitive closure
        anc_i = [u for u in range(N) if i in adj_true[u]]
        desc_j = list(adj_true[j])
        for u in anc_i:
            adj_true[u].update(desc_j)

    # First: for every model mask m, if bit i == 1 and bit j == 0, then (i, j) is FALSE.
    def is_separated(i: int, j: int, masks: list[int]) -> bool:
        for m in masks:
            if ((m >> i) & 1) and not ((m >> j) & 1):
                return True
        return False

    # Step 3a: Within each model-signature class, try proving equivalence to class rep (smallest order!)
    # If CC fails, immediately ask CaDiCaL at n=4, 5!
    for sat_phase in range(2):
        classes, masks = get_classes()
        print(f"\n[Phase {sat_phase}] Current classes: {len(classes)}, unique models: {len(unique_models)}")
        # Sort each class by (order, nvars, id)
        reps = []
        for cl in classes:
            cl.sort(key=lambda idx: (eqs[idx]["order"], eqs[idx]["nvars"], idx))
            r = cl[0]
            reps.append(r)
            for k in cl[1:]:
                for a, b in [(r, k), (k, r)]:
                    if b in adj_true[a] or is_separated(a, b, masks):
                        continue
                    pf = prove_implication_cc(eqs[a], eqs[b], max_terms=250 if sat_phase == 0 else 500, max_rounds=5 if sat_phase == 0 else 7)
                    if pf is not None:
                        add_true(a, b, pf)
                    else:
                        # Try CaDiCaL at n=4, then n=5
                        found = None
                        for sz in ([4, 5] if sat_phase == 0 else [4, 5, 6]):
                            T = sat_find_shelf_countermodel(sz, eqs[a], eqs[b], timeout_s=1.5)
                            if T is not None:
                                m = compute_model_mask(T, eqs, compiled)
                                unique_models[m] = (f"sat_n{sz}_E{a}_not_E{b}", T)
                                masks.append(m)
                                found = sz
                                break
                        if found:
                            pass

        # Step 3b: Between distinct class reps, find Hasse-like candidate edges (a -> b not yet separated and not yet proved)
        classes, masks = get_classes()
        reps = [sorted(cl, key=lambda idx: (eqs[idx]["order"], eqs[idx]["nvars"], idx))[0] for cl in classes]
        # Candidate partial order on reps: a <=_cand b iff every model satisfying a also satisfies b
        cand_imp: dict[int, set[int]] = {}
        for a in reps:
            cand_imp[a] = {b for b in reps if b != a and not is_separated(a, b, masks)}
        # Compute transitive reduction (Hasse cover edges) of cand_imp!
        cover_edges = []
        for a in reps:
            for b in cand_imp[a]:
                # Is there c in cand_imp[a] with b in cand_imp[c]?
                if not any(b in cand_imp[c] for c in cand_imp[a] if c != b):
                    cover_edges.append((a, b))
        print(f"  Candidate Hasse cover edges among {len(reps)} class reps: {len(cover_edges)}")
        proved_cov = 0
        sat_cov = 0
        unres_cov = []
        for a, b in cover_edges:
            if b in adj_true[a]:
                proved_cov += 1
                continue
            if is_separated(a, b, masks):
                sat_cov += 1
                continue
            pf = prove_implication_cc(eqs[a], eqs[b], max_terms=300 if sat_phase == 0 else 600, max_rounds=5 if sat_phase == 0 else 8)
            if pf is not None:
                add_true(a, b, pf)
                proved_cov += 1
            else:
                found = False
                for sz in ([4, 5] if sat_phase == 0 else [4, 5, 6, 7]):
                    T = sat_find_shelf_countermodel(sz, eqs[a], eqs[b], timeout_s=2.0)
                    if T is not None:
                        m = compute_model_mask(T, eqs, compiled)
                        unique_models[m] = (f"sat_n{sz}_E{a}_not_E{b}", T)
                        masks.append(m)
                        sat_cov += 1
                        found = True
                        break
                if not found:
                    unres_cov.append((a, b))
        print(f"  Cover edges: proved={proved_cov}, SAT-refuted={sat_cov}, unresolved={len(unres_cov)}")

    # Final tally across ALL N*N pairs!
    masks = list(unique_models.keys())
    n_true = 0
    n_false = 0
    n_open = 0
    open_samples = []
    for i in range(N):
        for j in range(N):
            if j in adj_true[i]:
                n_true += 1
            elif is_separated(i, j, masks):
                n_false += 1
            else:
                n_open += 1
                if len(open_samples) < 25:
                    open_samples.append((i, j))
    classes, _ = get_classes()
    print(f"\n=== FINAL TALLY ({time.time()-t0:.1f}s) ===")
    print(f"Equations: {N} | Distinct LD classes (upper bound): {len(classes)} | Unique models: {len(unique_models)}")
    print(f"TRUE  (proved):    {n_true:7d} / {N*N} ({100*n_true/(N*N):.3f}%)")
    print(f"FALSE (refuted):   {n_false:7d} / {N*N} ({100*n_false/(N*N):.3f}%)")
    print(f"OPEN  (remaining): {n_open:7d} / {N*N} ({100*n_open/(N*N):.3f}%)")
    for a, b in open_samples:
        print(f"  OPEN: E{a} ({eqs[a]['str']})  ==>  E{b} ({eqs[b]['str']})")

    # Save progress checkpoint to data/
    out_path = ROOT / "data" / "atlas_probe_checkpoint.json"
    out_path.write_text(json.dumps({
        "n_equations": N,
        "n_classes": len(classes),
        "n_models": len(unique_models),
        "n_true": n_true,
        "n_false": n_false,
        "n_open": n_open,
        "models": [{"name": name, "n": len(T), "table": T} for name, T in unique_models.values()],
        "open_sample": [{"a": a, "b": b, "eq_a": eqs[a]["str"], "eq_b": eqs[b]["str"]} for a, b in open_samples],
    }, indent=2), encoding="utf-8")
    print(f"Saved checkpoint to {out_path}")


if __name__ == "__main__":
    main()
