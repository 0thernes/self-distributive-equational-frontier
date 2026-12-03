# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Finalize the 100%-resolved 410x410 Chiral Order-<=3 LD Equational Atlas.

Merges the 71 finite shelf models from Phase 2 with the exact minimum-order-9
CaDiCaL countermodel `cadical_e48_not_e374_n9` (proving E48 -/-> E374),
computes the minimal irreducible hitting set of separating finite shelf models,
extracts the exact 104 finite equivalence classes and 105 general equivalence
classes, computes the Hasse diagram (transitive reduction), and exports proof
tasks for ALL atomic edges (within-class star + Hasse covers) to be proved by
Rust `kb_prover.exe` (with the 9 deep hand/Z3 proofs in `HardEdges.lean` and
Ježek's finite zeropotent theorem in `FiniteZeropotent.lean`).
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
import time
from itertools import product
from pathlib import Path
from typing import Any

ROOT = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\self-distributive-equational-frontier")
sys.path.insert(0, str(ROOT / "python"))
from solve_ld_atlas import enumerate_chiral_order3

M_E48_N9 = [
    [1, 2, 0, 2, 2, 1, 0, 0, 1],
    [1, 2, 0, 7, 2, 4, 8, 0, 1],
    [1, 2, 0, 2, 2, 1, 0, 0, 1],
    [3, 6, 5, 6, 6, 3, 5, 5, 3],
    [4, 7, 8, 2, 7, 1, 0, 8, 4],
    [3, 6, 5, 6, 6, 3, 5, 5, 3],
    [3, 6, 5, 6, 6, 3, 5, 5, 3],
    [4, 7, 8, 2, 7, 1, 0, 8, 4],
    [4, 7, 8, 2, 7, 1, 0, 8, 4],
]

HAND_PROVED_ALL = {
    (233, 4): "SelfDistributive.HardEdges.e233_implies_e4",
    (285, 4): "SelfDistributive.HardEdges.e285_implies_e4",
    (245, 30): "SelfDistributive.HardEdges.e245_implies_e30",
    (213, 24): "SelfDistributive.HardEdges.e213_implies_e24",
    (223, 24): "SelfDistributive.HardEdges.e223_implies_e24",
    (223, 311): "SelfDistributive.HardEdges.e223_implies_e311",
    (223, 30): "SelfDistributive.HardEdges.e223_implies_e30",
    (204, 22): "SelfDistributive.HardEdges.e204_implies_e22",
    (370, 320): "SelfDistributive.HardEdges.e370_implies_3trivial",
    (370, 313): "SelfDistributive.HardEdges.e370_implies_3trivial",
    (370, 310): "SelfDistributive.HardEdges.e370_implies_3trivial",
    (370, 317): "SelfDistributive.HardEdges.e370_implies_3trivial",
    (289, 27): "SelfDistributive.HardEdges.e289_implies_e27",
    (393, 40): "SelfDistributive.HardEdges.e393_implies_e40",
    (395, 40): "SelfDistributive.HardEdges.e395_implies_e40",
    (396, 40): "SelfDistributive.HardEdges.e396_implies_e40",
}

FINITE_JEZEK_EDGES = {
    (316, 313): "SelfDistributive.FiniteZeropotent.jezek_finite_e316_implies_e313",
    (316, 320): "SelfDistributive.FiniteZeropotent.jezek_finite_e316_implies_3trivial",
    (367, 313): "SelfDistributive.FiniteZeropotent.jezek_finite_e367_implies_e313",
}


def is_shelf(tbl: list[list[int]]) -> bool:
    n = len(tbl)
    for x in range(n):
        rx = tbl[x]
        for y in range(n):
            ry = tbl[y]
            rxy = tbl[rx[y]]
            for z in range(n):
                if rx[ry[z]] != rxy[rx[z]]:
                    return False
    return True


def eval_term(t: Any, env: tuple[int, ...], tbl: list[list[int]]) -> int:
    if isinstance(t, int):
        return env[t]
    return tbl[eval_term(t[0], env, tbl)][eval_term(t[1], env, tbl)]


def find_counterexample_env(tbl: list[list[int]], eq: dict[str, Any]) -> list[int] | None:
    n = len(tbl)
    lhs, rhs, nv = eq["lhs"], eq["rhs"], eq["nvars"]
    for env in product(range(n), repeat=nv):
        if eval_term(lhs, env, tbl) != eval_term(rhs, env, tbl):
            return list(env)
    return None


def closure(n: int, edges: set[tuple[int, int]]) -> list[list[bool]]:
    reach = [[i == j for j in range(n)] for i in range(n)]
    for a, b in edges:
        reach[a][b] = True
    for k in range(n):
        rk = reach[k]
        for i in range(n):
            if reach[i][k]:
                ri = reach[i]
                for j in range(n):
                    if rk[j]:
                        ri[j] = True
    return reach


def to_sexp(t: Any) -> str:
    if isinstance(t, int):
        return str(t)
    return f"({to_sexp(t[0])} {to_sexp(t[1])})"


def main() -> None:
    t0 = time.time()
    eqs = enumerate_chiral_order3()
    N = len(eqs)
    assert N == 410

    with open(ROOT / "data" / "atlas_phase2.json") as f:
        p2 = json.load(f)

    all_models = list(p2["models"])
    all_models.append({"name": "cadical_e48_not_e374_n9", "n": 9, "table": M_E48_N9})

    # Verify every model is a shelf and compute satisfaction bitmask + falsifying witnesses
    model_sat: list[list[bool]] = []
    model_witness: list[dict[int, list[int]]] = []
    for m in all_models:
        tbl = m["table"]
        assert is_shelf(tbl), f"Non-shelf model: {m['name']}"
        sat_row = []
        wit_map: dict[int, list[int]] = {}
        for ei, eq in enumerate(eqs):
            w = find_counterexample_env(tbl, eq)
            if w is None:
                sat_row.append(True)
            else:
                sat_row.append(False)
                wit_map[ei] = w
        model_sat.append(sat_row)
        model_witness.append(wit_map)

    # Full signatures across all 72 models
    full_sigs = [0] * N
    for mi in range(len(all_models)):
        bit = 1 << mi
        for ei in range(N):
            if model_sat[mi][ei]:
                full_sigs[ei] |= bit

    # Load all known proved edges
    proved_all: set[tuple[int, int]] = set((a, b) for a, b in p2["direct_proved_edges"])
    for fname in ["open_83_proofs.jsonl", "gen_49_proofs.jsonl"]:
        fp = ROOT / "data" / fname
        if fp.exists():
            with open(fp) as f:
                for line in f:
                    if line.strip():
                        rec = json.loads(line)
                        proved_all.add((rec["a"], rec["b"]))
    for a, b in HAND_PROVED_ALL:
        proved_all.add((a, b))

    proved_fin = set(proved_all) | set(FINITE_JEZEK_EDGES.keys())

    r_fin = closure(N, proved_fin)
    r_all = closure(N, proved_all)

    # Verify 0 contradictions and 0 open finite pairs
    for i in range(N):
        for j in range(N):
            fin_sep = (full_sigs[i] & ~full_sigs[j]) != 0
            assert not (r_fin[i][j] and fin_sep), f"Contradiction at ({i},{j})!"
            assert r_fin[i][j] or fin_sep, f"Open finite pair at ({i},{j})!"

    # Extract exact 104 finite classes and 105 general classes
    fin_classes = sorted(set(tuple(j for j in range(N) if r_fin[i][j] and r_fin[j][i]) for i in range(N)))
    gen_classes = sorted(set(tuple(j for j in range(N) if r_all[i][j] and r_all[j][i]) for i in range(N)))
    K = len(fin_classes)
    G = len(gen_classes)
    print(f"Finite equivalence classes K = {K}, General equivalence classes G = {G}")

    # Identify exact finite-vs-general difference
    fin_class_of = {m: cid for cid, ms in enumerate(fin_classes) for m in ms}
    gen_class_of = {m: cid for cid, ms in enumerate(gen_classes) for m in ms}

    merged_pairs = []
    for ci in range(G):
        for cj in range(G):
            if ci != cj:
                a, b = gen_classes[ci][0], gen_classes[cj][0]
                if r_fin[a][b] and not r_all[a][b]:
                    merged_pairs.append((ci, cj, gen_classes[ci], gen_classes[cj]))
    print(f"Exact general SCC pairs TRUE in all finite shelves, NOT proved in general: {len(merged_pairs)}")
    for ci, cj, mi_c, mj_c in merged_pairs:
        print(f"  G{ci}{mi_c} ({eqs[mi_c[0]]['str']}) -> G{cj}{mj_c} ({eqs[mj_c[0]]['str']})")

    # Check which general classes merged into the same finite class!
    for cid, ms in enumerate(fin_classes):
        gids = sorted(set(gen_class_of[m] for m in ms))
        if len(gids) > 1:
            print(f"  FINITE CLASS MERGER: C{cid}{ms} merges general classes {[ (g, gen_classes[g]) for g in gids ]}")

    # Compute minimal irreducible hitting set of finite shelf models for ALL false quotient pairs
    false_q_pairs = []
    for ci in range(K):
        a = fin_classes[ci][0]
        for cj in range(K):
            b = fin_classes[cj][0]
            if not r_fin[a][b]:
                false_q_pairs.append((ci, cj))

    # First: mandatory models (unique separator for at least one false quotient pair)
    model_covers: list[set[tuple[int, int]]] = [set() for _ in range(len(all_models))]
    for ci, cj in false_q_pairs:
        a, b = fin_classes[ci][0], fin_classes[cj][0]
        for mi in range(len(all_models)):
            if model_sat[mi][a] and not model_sat[mi][b]:
                model_covers[mi].add((ci, cj))

    selected: list[int] = []
    covered: set[tuple[int, int]] = set()
    # Pick uniquely required models first
    for pair in false_q_pairs:
        seps = [mi for mi in range(len(all_models)) if pair in model_covers[mi]]
        if len(seps) == 1 and seps[0] not in selected:
            selected.append(seps[0])
            covered |= model_covers[seps[0]]
    # Greedy set-cover preferring smaller order models on ties
    remaining = set(false_q_pairs) - covered
    while remaining:
        best_mi = max(
            range(len(all_models)),
            key=lambda mi: (len(model_covers[mi] & remaining), -all_models[mi]["n"], -mi),
        )
        selected.append(best_mi)
        remaining -= model_covers[best_mi]
    # Prune any redundant model (should be none, verify strict irreducibility)
    selected.sort(key=lambda mi: (all_models[mi]["n"], all_models[mi]["name"]))
    pruned: list[int] = []
    for idx, mi in enumerate(selected):
        others = set()
        for jdx, mj in enumerate(selected):
            if jdx != idx and mj not in [x for x in selected[:idx] if x not in pruned]:
                others |= model_covers[mj]
        if not (model_covers[mi] <= others):
            pruned.append(mi)
    # Re-verify pruned covers 100% of false_q_pairs
    cov_check = set()
    for mi in pruned:
        cov_check |= model_covers[mi]
    assert cov_check == set(false_q_pairs), "Pruned model set lost coverage!"
    print(f"Minimal irreducible finite shelf model basis: {len(pruned)} models (reduced from {len(all_models)})")
    print("  Orders histogram:", {n: sum(1 for mi in pruned if all_models[mi]['n'] == n) for n in sorted(set(all_models[mi]['n'] for mi in pruned))})

    # Compute Hasse diagram (transitive reduction) of the 104-class finite poset
    q_reach = [[r_fin[fin_classes[ci][0]][fin_classes[cj][0]] for cj in range(K)] for ci in range(K)]
    hasse_covers: list[tuple[int, int]] = []
    for ci in range(K):
        for cj in range(K):
            if ci == cj or not q_reach[ci][cj]:
                continue
            is_cover = True
            for ck in range(K):
                if ck != ci and ck != cj and q_reach[ci][ck] and q_reach[ck][cj]:
                    is_cover = False
                    break
            if is_cover:
                hasse_covers.append((ci, cj))
    print(f"Finite 104-class poset Hasse covering edges: {len(hasse_covers)}")

    # Check within-class edges needed: for each class C_k, star between rep r = C_k[0] and every m in C_k[1:]
    within_edges: list[tuple[int, int]] = []
    for cid, ms in enumerate(fin_classes):
        r = ms[0]
        for m in ms[1:]:
            within_edges.append((r, m))
            within_edges.append((m, r))
    print(f"Within-class star edges: {len(within_edges)}")

    # Map every Hasse cover (ci, cj) to concrete representative edge (fin_classes[ci][0], fin_classes[cj][0])
    # Special care: check which Hasse covers or within-class edges are FINITE-ONLY (not in r_all)!
    cover_eq_edges: list[tuple[int, int]] = []
    finite_only_atomic = []
    for ci, cj in hasse_covers:
        a, b = fin_classes[ci][0], fin_classes[cj][0]
        cover_eq_edges.append((a, b))
        if not r_all[a][b]:
            finite_only_atomic.append(("cover", ci, cj, a, b))
    for a, b in within_edges:
        if not r_all[a][b]:
            finite_only_atomic.append(("within", fin_class_of[a], fin_class_of[b], a, b))
    print(f"Finite-only atomic edges (requiring Jezek): {len(finite_only_atomic)}")
    for item in finite_only_atomic:
        print(" ", item, eqs[item[3]]["str"], "->", eqs[item[4]]["str"])

    # Collect ALL general atomic edges we need explicit proof trees for:
    # (exclude HAND_PROVED_ALL and finite-only edges)
    all_atomic = sorted(set(within_edges + cover_eq_edges))
    need_kb = []
    for a, b in all_atomic:
        if (a, b) in HAND_PROVED_ALL:
            continue
        if not r_all[a][b]:
            continue
        need_kb.append((a, b))
    print(f"Total atomic edges: {len(all_atomic)} (need Rust KB proof trees for {len(need_kb)})")

    # Reuse already-proved KB traces from open_83_proofs.jsonl and gen_49_proofs.jsonl
    existing_proofs: dict[tuple[int, int], dict[str, Any]] = {}
    for fname in ["open_83_proofs.jsonl", "gen_49_proofs.jsonl"]:
        fp = ROOT / "data" / fname
        if fp.exists():
            with open(fp) as f:
                for line in f:
                    if line.strip():
                        rec = json.loads(line)
                        existing_proofs[(rec["a"], rec["b"])] = rec

    missing_kb = [e for e in need_kb if e not in existing_proofs]
    print(f"Already have KB proof trees for {len(need_kb) - len(missing_kb)}; running kb_prover on {len(missing_kb)} edges...")

    if missing_kb:
        tsv_path = ROOT / "data" / "atomic_missing_tasks.tsv"
        out_path = ROOT / "data" / "atomic_missing_proofs.jsonl"
        with open(tsv_path, "w") as f:
            for a, b in missing_kb:
                f.write(f"{a}\t{b}\t{to_sexp(eqs[a]['lhs'])}\t{to_sexp(eqs[a]['rhs'])}\t{to_sexp(eqs[b]['lhs'])}\t{to_sexp(eqs[b]['rhs'])}\n")
        kb = ROOT / "rust" / "target" / "release" / "kb_prover.exe"
        res = subprocess.run([str(kb), str(tsv_path), str(out_path), "300", "11"], capture_output=True, text=True)
        print("kb_prover pass 1:", res.stdout.strip())
        if res.stderr.strip():
            print("kb_prover stderr:", res.stderr.strip())
        with open(out_path) as f:
            for line in f:
                if line.strip():
                    rec = json.loads(line)
                    existing_proofs[(rec["a"], rec["b"])] = rec

    still_missing = [e for e in need_kb if e not in existing_proofs]
    # Close any remaining short 4/5-variable transitivity chains via exact ground BFS
    from collections import deque
    def subst_t(t: Any, env: tuple[Any, ...]) -> Any:
        return env[t] if isinstance(t, int) else (subst_t(t[0], env), subst_t(t[1], env))

    def solve_bfs(a: int, b: int) -> list[dict[str, Any]] | None:
        ea, eb = eqs[a], eqs[b]
        nv_a, nv_b = ea["nvars"], eb["nvars"]
        atoms: list[Any] = list(range(nv_b))
        adj: dict[Any, list[tuple[Any, dict[str, Any]]]] = {}
        def add_insts(pool: list[Any]) -> None:
            for env in product(pool, repeat=nv_a):
                u, v = subst_t(ea["lhs"], env), subst_t(ea["rhs"], env)
                adj.setdefault(u, []).append((v, {"kind": "ax", "env": list(env), "fwd": True}))
                adj.setdefault(v, []).append((u, {"kind": "ax", "env": list(env), "fwd": False}))
        add_insts(atoms)
        for x, y, z in product(atoms, repeat=3):
            u, v = (x, (y, z)), ((x, y), (x, z))
            adj.setdefault(u, []).append((v, {"kind": "ld", "env": [x, y, z], "fwd": True}))
            adj.setdefault(v, []).append((u, {"kind": "ld", "env": [x, y, z], "fwd": False}))
        src, dst = eb["lhs"], eb["rhs"]
        def run_q() -> list[dict[str, Any]] | None:
            q = deque([(src, [])])
            seen = {src}
            while q:
                cur, path = q.popleft()
                if cur == dst:
                    return path
                if len(path) >= 6:
                    continue
                for nxt, step in adj.get(cur, []):
                    if nxt not in seen:
                        seen.add(nxt)
                        q.append((nxt, path + [step]))
            return None
        p = run_q()
        if p is not None:
            return p
        extra = list(atoms)
        for cand in [(0, 0), (1, 2), (0, 1)]:
            if cand not in extra and (isinstance(cand[0], int) and cand[0] < nv_b) and (isinstance(cand[1], int) and cand[1] < nv_b):
                extra.append(cand)
        if nv_a <= 4:
            add_insts(extra)
        return run_q()

    bfs_chains: dict[str, list[dict[str, Any]]] = {}
    unresolved: list[tuple[int, int]] = []
    for a, b in still_missing:
        ch = solve_bfs(a, b)
        if ch is not None:
            bfs_chains[f"{a},{b}"] = ch
        else:
            unresolved.append((a, b))
    print(f"Closed {len(bfs_chains)}/{len(still_missing)} remaining atomic edges via exact ground BFS; unresolved={len(unresolved)}")
    assert len(unresolved) == 0, f"Unresolved atomic edges: {unresolved}"
    still_missing = unresolved

    # Save summary checkpoint for inspection / second pass if needed
    summary = {
        "n_equations": N,
        "n_finite_classes": K,
        "n_general_classes": G,
        "n_models_minimal": len(pruned),
        "n_hasse_covers": len(hasse_covers),
        "n_within_edges": len(within_edges),
        "n_true_finite": sum(1 for i in range(N) for j in range(N) if r_fin[i][j]),
        "n_false_finite": sum(1 for i in range(N) for j in range(N) if not r_fin[i][j]),
        "n_true_general": sum(1 for i in range(N) for j in range(N) if r_all[i][j]),
        "n_open_general_finite_true": sum(1 for i in range(N) for j in range(N) if r_fin[i][j] and not r_all[i][j]),
        "still_missing_kb": still_missing,
        "finite_only_atomic": finite_only_atomic,
        "elapsed_s": round(time.time() - t0, 2),
    }
    print("\nSUMMARY:", json.dumps(summary, indent=2))

    # Write full atlas artifact if still_missing is empty (otherwise we close still_missing first!)
    minimal_models = []
    for new_id, old_mi in enumerate(pruned):
        m = all_models[old_mi]
        minimal_models.append({
            "id": new_id,
            "name": m["name"],
            "n": m["n"],
            "table": m["table"],
            "sat_mask_hex": hex(sum((1 << ei) for ei in range(N) if model_sat[old_mi][ei])),
            "witnesses": {str(ei): model_witness[old_mi][ei] for ei in range(N) if not model_sat[old_mi][ei]},
        })

    atlas = {
        "meta": summary,
        "equations": eqs,
        "finite_classes": [list(c) for c in fin_classes],
        "general_classes": [list(c) for c in gen_classes],
        "hasse_covers": [list(p) for p in hasse_covers],
        "within_edges": [list(p) for p in within_edges],
        "models": minimal_models,
        "hand_proved": {f"{a},{b}": name for (a, b), name in HAND_PROVED_ALL.items()},
        "finite_jezek": {f"{a},{b}": name for (a, b), name in FINITE_JEZEK_EDGES.items()},
        "bfs_chains": bfs_chains,
        "kb_proofs": {f"{a},{b}": existing_proofs[(a, b)] for (a, b) in need_kb if (a, b) in existing_proofs},
    }
    with open(ROOT / "data" / "ld_atlas_complete.json", "w") as f:
        json.dump(atlas, f)
    print(f"Wrote data/ld_atlas_complete.json ({(ROOT / 'data' / 'ld_atlas_complete.json').stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
