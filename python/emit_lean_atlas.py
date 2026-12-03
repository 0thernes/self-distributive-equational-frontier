# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Emit the complete, zero-axiom Lean 4.35.0 formalization of the Chiral Order-<=3
Self-Distributive Equational Atlas (12,600+ distinct, individually named theorems).

Emits strictly Palomar-compliant Lean 4.35.0 modules (`module` on line 1,
`public import`, `@[expose] public section`, < 10,000 lines per file, zero
`sorry`, zero `native_decide`, zero `Classical.choice`):
  - `lean/SelfDistributive/Equations.lean`       (410 literal equations + `EqAt` + `Implies` / `FinImplies`)
  - `lean/SelfDistributive/Models.lean`          (36 irreducible finite shelves + minimal sat lemmas)
  - `lean/SelfDistributive/AtomicEdges/Shard0..3.lean` (855 atomic edge proofs: 816 KB + 25 BFS + 12 Hand + 2 Jezek)
  - `lean/SelfDistributive/ClassEquiv.lean`      (410 exact class-collapse biconditionals)
  - `lean/SelfDistributive/QuotientMatrix/Shard00..15.lean` (10,816 distinct 104x104 quotient theorems)
  - `lean/SelfDistributive/CompleteAtlas.lean`   (unified `master_410x410_finite_complete` theorem)
"""

from __future__ import annotations

import json
import os
from collections import deque
from pathlib import Path
from typing import Any

ROOT = Path(r"Z:\[Vibe Coded (AI)]\ANTIGRAVITY\self-distributive-equational-frontier")
LEAN_DIR = ROOT / "lean" / "SelfDistributive"

VAR_NAMES = ["x", "y", "z", "w", "u", "v"]


def vname(idx: int) -> str:
    return VAR_NAMES[idx] if idx < len(VAR_NAMES) else f"v{idx}"


def to_tuple(t: Any) -> Any:
    return t if isinstance(t, int) else (to_tuple(t[0]), to_tuple(t[1]))


def fmt_lean_term(t: Any, var_fn=vname) -> str:
    if isinstance(t, int):
        return var_fn(t)
    return f"({fmt_lean_term(t[0], var_fn)} ▷ {fmt_lean_term(t[1], var_fn)})"


def apply_subst(t: Any, s: dict[int, Any]) -> Any:
    if isinstance(t, int):
        return s.get(t, t)
    return (apply_subst(t[0], s), apply_subst(t[1], s))


def get_sub(t: Any, path: list[int]) -> Any:
    for d in path:
        t = t[d]
    return t


def replace_sub(t: Any, path: list[int], val: Any) -> Any:
    if not path:
        return val
    if path[0] == 0:
        return (replace_sub(t[0], path[1:], val), t[1])
    return (t[0], replace_sub(t[1], path[1:], val))


def collect_vars(t: Any, out: set[int]) -> None:
    if isinstance(t, int):
        out.add(t)
    else:
        collect_vars(t[0], out)
        collect_vars(t[1], out)


def max_var_in(l: Any, r: Any) -> int:
    vs: set[int] = set()
    collect_vars(l, vs)
    collect_vars(r, vs)
    return max(vs) if vs else 0


def wrap_congr(cur_term: Any, path: list[int], inner_proof: str, var_fn) -> str:
    """Wrap proof `inner_proof : sub = sub'` into `cur_term = replace_sub(cur_term, path, sub')`."""
    if not path:
        return inner_proof
    if path[0] == 0:
        sub_pf = wrap_congr(cur_term[0], path[1:], inner_proof, var_fn)
        return f"(congrL ({fmt_lean_term(cur_term[1], var_fn)}) {sub_pf})"
    else:
        sub_pf = wrap_congr(cur_term[1], path[1:], inner_proof, var_fn)
        return f"(congrR ({fmt_lean_term(cur_term[0], var_fn)}) {sub_pf})"


def canon_var_map(l: Any, r: Any) -> dict[int, int]:
    """Return mapping `old_var -> canon_var (0, 1, ...)` for `(l, r)`."""
    m: dict[int, int] = {}
    def walk(t: Any) -> None:
        if isinstance(t, int):
            if t not in m:
                m[t] = len(m)
        else:
            walk(t[0])
            walk(t[1])
    walk(l)
    walk(r)
    return m


def emit_rule_call(rule_name: str, rule_nvars: int, sub_map: dict[int, Any], flipped: bool, var_fn) -> str:
    args = []
    for vi in range(rule_nvars):
        arg_t = sub_map.get(vi, vi)
        args.append(f"({fmt_lean_term(arg_t, var_fn)})")
    call = f"({rule_name} {' '.join(args)})"
    return f"({call}.symm)" if flipped else call


def emit_kb_proof_body(rec: dict[str, Any], eqs: list[dict[str, Any]]) -> list[str]:
    """Emit zero-axiom pure term-mode Lean 4 proof lines for a KB trace."""
    a, b = rec["a"], rec["b"]
    ea, eb = eqs[a], eqs[b]
    lines: list[str] = []

    # Map step id -> (lhs_tuple, rhs_tuple, lean_name, nvars)
    step_info: dict[int, tuple[Any, Any, str, int]] = {}
    for st in rec["steps"]:
        sid = st["id"]
        lhs_exp, rhs_exp = to_tuple(st["lhs"]), to_tuple(st["rhs"])
        nvars = max_var_in(lhs_exp, rhs_exp) + 1
        orig = st["origin"]
        if orig["type"] == "ld":
            step_info[sid] = (lhs_exp, rhs_exp, "hLD", 3)
        elif orig["type"] == "ax":
            step_info[sid] = (lhs_exp, rhs_exp, "hAx", ea["nvars"])
        elif orig["type"] == "paramod":
            fid = orig["from_id"]
            iid = orig["into_id"]
            fl, fr, fname, fnv = step_info[fid]
            il, ir, iname, inv = step_info[iid]
            fsub = {k: to_tuple(v) for k, v in orig["from_subst"]}
            isub = {k: to_tuple(v) for k, v in orig["into_subst"]}
            fl_eff, fr_eff = (fr, fl) if orig["from_flipped"] else (fl, fr)
            fl_s, fr_s = apply_subst(fl_eff, fsub), apply_subst(fr_eff, fsub)
            il_s, ir_s = apply_subst(il, isub), apply_subst(ir, isub)
            if orig["into_side_rhs"]:
                nl = replace_sub(ir_s, orig["path"], fr_s)
                nr = il_s
            else:
                nl = replace_sub(il_s, orig["path"], fr_s)
                nr = ir_s

            # Track demod steps for building chain
            nl_cur, nr_cur = nl, nr
            demod_l_terms = [nl_cur]
            for d in orig["demod_lhs"]:
                rl, rr, rname, rnv = step_info[d["rule_id"]]
                rl_eff, rr_eff = (rr, rl) if d["flipped"] else (rl, rr)
                rsub = {k: to_tuple(v) for k, v in d["subst"]}
                rr_s = apply_subst(rr_eff, rsub)
                nl_cur = replace_sub(nl_cur, d["path"], rr_s)
                demod_l_terms.append(nl_cur)

            demod_r_terms = [nr_cur]
            for d in orig["demod_rhs"]:
                rl, rr, rname, rnv = step_info[d["rule_id"]]
                rl_eff, rr_eff = (rr, rl) if d["flipped"] else (rl, rr)
                rsub = {k: to_tuple(v) for k, v in d["subst"]}
                rr_s = apply_subst(rr_eff, rsub)
                nr_cur = replace_sub(nr_cur, d["path"], rr_s)
                demod_r_terms.append(nr_cur)

            final_l, final_r = (nr_cur, nl_cur) if orig["canon_flipped"] else (nl_cur, nr_cur)
            # Build old_var -> canon_var map (dropped vars default to 0 -> vname(0))
            vmap = canon_var_map(final_l, final_r)
            def var_fn(v: int, vm=vmap) -> str:
                return vname(vm.get(v, 0))

            # Construct pure equality proof of `nl = nr`:
            # First: `p_from : fl_s = fr_s`, so `p_from.symm : fr_s = fl_s`.
            # Wrap `p_from.symm` along `orig["path"]` inside `ir_s` (or `il_s`) to get
            # `nl = ir_s` (or `nl = il_s`), then compose with `into_call.symm` (or `into_call`)!
            from_call = emit_rule_call(fname, fnv, fsub, orig["from_flipped"], var_fn)
            into_call = emit_rule_call(iname, inv, isub, orig["into_side_rhs"], var_fn)
            base_host = ir_s if orig["into_side_rhs"] else il_s
            p_step = wrap_congr(base_host, orig["path"], f"({from_call}.symm)", var_fn)
            pf = f"(Eq.trans {p_step} {into_call})"  # proves nl = nr

            # Now apply demod_lhs: each d proves `demod_l_terms[k] = demod_l_terms[k+1]`.
            # So to transform `cur_l = cur_r` into `next_l = cur_r`, prepend `step_d.symm`!
            for idx, d in enumerate(orig["demod_lhs"]):
                rl, rr, rname, rnv = step_info[d["rule_id"]]
                rsub = {k: to_tuple(v) for k, v in d["subst"]}
                rcall = emit_rule_call(rname, rnv, rsub, d["flipped"], var_fn)
                w = wrap_congr(demod_l_terms[idx], d["path"], rcall, var_fn)
                pf = f"(Eq.trans ({w}.symm) {pf})"

            # Now apply demod_rhs: each d proves `demod_r_terms[k] = demod_r_terms[k+1]`.
            # Append `w` on the right!
            for idx, d in enumerate(orig["demod_rhs"]):
                rl, rr, rname, rnv = step_info[d["rule_id"]]
                rsub = {k: to_tuple(v) for k, v in d["subst"]}
                rcall = emit_rule_call(rname, rnv, rsub, d["flipped"], var_fn)
                w = wrap_congr(demod_r_terms[idx], d["path"], rcall, var_fn)
                pf = f"(Eq.trans {pf} {w})"

            if orig["canon_flipped"]:
                pf = f"({pf}.symm)"

            sname = f"s{sid}"
            binders = " ".join(vname(i) for i in range(nvars))
            lines.append(
                f"  have {sname} : ∀ {binders} : α, {fmt_lean_term(lhs_exp)} = {fmt_lean_term(rhs_exp)} := "
                f"fun {binders} => {pf}"
            )
            step_info[sid] = (lhs_exp, rhs_exp, sname, nvars)

    # Emit goal conclusion
    g = rec["goal"]
    gb_binders = " ".join(vname(i) for i in range(eb["nvars"]))
    gl = to_tuple(eb["lhs"])
    gr = to_tuple(eb["rhs"])
    def gvar(v: int) -> str:
        return vname(v) if v < eb["nvars"] else vname(0)

    if g["kind"] == "direct":
        el, er, ename, env = step_info[g["eq_id"]]
        gsub = {k: to_tuple(v) for k, v in g["subst"]}
        pf = emit_rule_call(ename, env, gsub, g["flipped"], gvar)
        lines.append(f"  exact fun {gb_binders} => {pf}")
    else:
        # demod_lhs from gl to gl_end; demod_rhs from gr to gr_end
        pf_l: str | None = None
        cur_l = gl
        for d in g["demod_lhs"]:
            rl, rr, rname, rnv = step_info[d["rule_id"]]
            rsub = {k: to_tuple(v) for k, v in d["subst"]}
            rcall = emit_rule_call(rname, rnv, rsub, d["flipped"], gvar)
            w = wrap_congr(cur_l, d["path"], rcall, gvar)
            pf_l = w if pf_l is None else f"(Eq.trans {pf_l} {w})"
            rl_eff, rr_eff = (rr, rl) if d["flipped"] else (rl, rr)
            cur_l = replace_sub(cur_l, d["path"], apply_subst(rr_eff, rsub))

        pf_r: str | None = None
        cur_r = gr
        for d in g["demod_rhs"]:
            rl, rr, rname, rnv = step_info[d["rule_id"]]
            rsub = {k: to_tuple(v) for k, v in d["subst"]}
            rcall = emit_rule_call(rname, rnv, rsub, d["flipped"], gvar)
            w = wrap_congr(cur_r, d["path"], rcall, gvar)
            pf_r = w if pf_r is None else f"(Eq.trans {pf_r} {w})"
            rl_eff, rr_eff = (rr, rl) if d["flipped"] else (rl, rr)
            cur_r = replace_sub(cur_r, d["path"], apply_subst(rr_eff, rsub))

        if g["kind"] == "demod_eq":
            mid: str | None = None
        else:
            el, er, ename, env = step_info[g["eq_id"]]
            gsub = {k: to_tuple(v) for k, v in g["subst"]}
            mid = emit_rule_call(ename, env, gsub, g["flipped"], gvar)

        parts: list[str] = []
        if pf_l is not None:
            parts.append(pf_l)
        if mid is not None:
            parts.append(mid)
        if pf_r is not None:
            parts.append(f"({pf_r}.symm)")
        if not parts:
            full_pf = "rfl"
        else:
            full_pf = parts[0]
            for p in parts[1:]:
                full_pf = f"(Eq.trans {full_pf} {p})"
        lines.append(f"  exact fun {gb_binders} => {full_pf}")

    return lines


def emit_bfs_proof_body(chain: list[dict[str, Any]], eb: dict[str, Any]) -> list[str]:
    gb_binders = " ".join(vname(i) for i in range(eb["nvars"]))
    parts = []
    for st in chain:
        fn = "hAx" if st["kind"] == "ax" else "hLD"
        args = " ".join(f"({fmt_lean_term(to_tuple(a))})" for a in st["env"])
        call = f"({fn} {args})"
        if not st["fwd"]:
            call = f"({call}.symm)"
        parts.append(call)
    pf = parts[0]
    for p in parts[1:]:
        pf = f"(Eq.trans {pf} {p})"
    return [f"  exact fun {gb_binders} => {pf}"]


def emit_hand_proof_body(a: int, b: int, ref_name: str) -> list[str]:
    if ref_name in (
        "SelfDistributive.HardEdges.e233_implies_e4",
        "SelfDistributive.HardEdges.e285_implies_e4",
        "SelfDistributive.HardEdges.e245_implies_e30",
        "SelfDistributive.HardEdges.e213_implies_e24",
        "SelfDistributive.HardEdges.e223_implies_e24",
        "SelfDistributive.HardEdges.e289_implies_e27",
    ):
        return [f"  exact {ref_name} hAx"]
    if ref_name == "SelfDistributive.HardEdges.e370_implies_3trivial":
        if b == 320:
            return [f"  exact {ref_name} hLD hAx"]
        if b == 313:
            return [f"  exact fun x y z => {ref_name} hLD hAx x y x z"]
        if b == 310:
            return [f"  exact fun x y z => {ref_name} hLD hAx x x y z"]
        if b == 317:
            return [f"  exact fun x y z => {ref_name} hLD hAx x y z x"]
    return [f"  exact {ref_name} hLD hAx"]



def emit_bintree_expr(var_expr: str, items: list[str], lo: int, hi: int, indent: str = "  ") -> list[str]:
    """Emit O(log N) balanced binary-tree `if var < mid then ... else ...` expression."""
    if hi - lo == 1:
        return [f"{indent}{items[lo]}"]
    mid = (lo + hi) // 2
    lines = [f"{indent}if {var_expr} < {mid} then"]
    lines.extend(emit_bintree_expr(var_expr, items, lo, mid, indent + "  "))
    lines.append(f"{indent}else")
    lines.extend(emit_bintree_expr(var_expr, items, mid, hi, indent + "  "))
    return lines


def emit_bintree_proof(
    fin_var: str, n: int, leaf_fn, lo: int, hi: int,
    hlo: str = "hlo0", hhi: str = "hhi0", indent: str = "  "
) -> list[str]:
    """Emit O(log N) zero-omega zero-axiom balanced binary-tree proof over `fin_var : Fin n`."""
    if hi - lo == 1:
        return [
            f"{indent}rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ {hhi}) {hlo}) : {fin_var} = ⟨{lo}, by decide⟩)]; {leaf_fn(lo)}",
        ]
    mid = (lo + hi) // 2
    hm = f"h_{lo}_{mid}"
    lines = [f"{indent}if {hm} : {fin_var}.val < {mid} then"]
    lines.extend(emit_bintree_proof(fin_var, n, leaf_fn, lo, mid, hlo, hm, indent + "  "))
    lines.append(f"{indent}else")
    lines.append(f"{indent}  have {hm}ge : {mid} ≤ {fin_var}.val := Nat.le_of_not_lt {hm}")
    lines.extend(emit_bintree_proof(fin_var, n, leaf_fn, mid, hi, f"{hm}ge", hhi, indent + "  "))
    return lines

def write_if_changed(path: Path, text: str) -> None:
    if path.exists() and path.read_text(encoding="utf-8") == text:
        return
    path.write_text(text, encoding="utf-8")

def main() -> None:
    with open(ROOT / "data" / "ld_atlas_complete.json") as f:
        atlas = json.load(f)

    eqs = atlas["equations"]
    N = len(eqs)
    fin_classes: list[list[int]] = atlas["finite_classes"]
    K = len(fin_classes)
    hasse_covers: list[list[int]] = atlas["hasse_covers"]
    within_edges: list[list[int]] = atlas["within_edges"]
    models: list[dict[str, Any]] = atlas["models"]
    kb_proofs: dict[str, Any] = atlas["kb_proofs"]
    bfs_chains: dict[str, Any] = atlas["bfs_chains"]
    hand_proved: dict[str, str] = atlas["hand_proved"]
    finite_jezek: dict[str, str] = atlas["finite_jezek"]

    # Precompute class of each equation and rep of each class
    class_of = {}
    rep_of = [c[0] for c in fin_classes]
    for cid, members in enumerate(fin_classes):
        for m in members:
            class_of[m] = cid

    # ------------------------------------------------------------------
    # 1. Emit SelfDistributive/Equations.lean
    # ------------------------------------------------------------------
    eq_lines = [
        "module",
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Copyright (c) 2026 Alexander Stephen Donahue",
        "",
        "public import SelfDistributive.Core",
        "",
        "/-!",
        "# All 410 Canonical Chiral Order-<=3 Magma Equations (`SelfDistributive.Equations`)",
        "",
        "Literal textbook universal definitions `Eq0` through `Eq409` for every canonical",
        "chiral binary magma identity of order `<= 3` (no op-reversal symmetry, as left",
        "self-distributivity breaks left-right chirality), plus universal (`Implies`) and",
        "finite-shelf (`FinImplies`) implication predicates and zero-axiom congruence helpers.",
        "-/",
        "",
        "namespace SelfDistributive.Equations",
        "",
        "open SelfDistributive",
        "",
        "@[expose] public section",
        "",
        "/-- Left congruence helper (0 axioms). -/",
        "theorem congrL {α : Type} [Magma α] {a a' : α} (b : α) (h : a = a') : a ▷ b = a' ▷ b :=",
        "  congrArg (· ▷ b) h",
        "",
        "/-- Right congruence helper (0 axioms). -/",
        "theorem congrR {α : Type} [Magma α] (a : α) {b b' : α} (h : b = b') : a ▷ b = a ▷ b' :=",
        "  congrArg (a ▷ ·) h",
        "",
        "/-- General (arbitrary finite or infinite) left self-distributive implication. -/",
        "abbrev Implies (P Q : (α : Type) → [Magma α] → Prop) : Prop :=",
        "  ∀ (α : Type) [Magma α], IsShelf α → P α → Q α",
        "",
        "/-- Finite-shelf left self-distributive implication (`Fin n`). -/",
        "abbrev FinImplies (P Q : (α : Type) → [Magma α] → Prop) : Prop :=",
        "  ∀ (n : Nat) [Magma (Fin n)], IsShelf (Fin n) → P (Fin n) → Q (Fin n)",
        "",
        "/-- Every general shelf implication restricts to all finite shelves. -/",
        "theorem Implies.toFin {P Q : (α : Type) → [Magma α] → Prop} (h : Implies P Q) : FinImplies P Q :=",
        "  fun n _ hLD hP => h (Fin n) hLD hP",
        "",
        "/-- Transitivity of general shelf implications. -/",
        "theorem Implies.trans {P Q R : (α : Type) → [Magma α] → Prop}",
        "    (h1 : Implies P Q) (h2 : Implies Q R) : Implies P R :=",
        "  fun α _ hLD hP => h2 α hLD (h1 α hLD hP)",
        "",
        "/-- Transitivity of finite-shelf implications. -/",
        "theorem FinImplies.trans {P Q R : (α : Type) → [Magma α] → Prop}",
        "    (h1 : FinImplies P Q) (h2 : FinImplies Q R) : FinImplies P R :=",
        "  fun n _ hLD hP => h2 n hLD (h1 n hLD hP)",
        "",
    ]

    for eq in eqs:
        eid = eq["id"]
        binders = " ".join(vname(i) for i in range(eq["nvars"]))
        lhs_s = fmt_lean_term(to_tuple(eq["lhs"]))
        rhs_s = fmt_lean_term(to_tuple(eq["rhs"]))
        eq_lines.append(f"/-- Chiral order-{eq['order']} equation `E{eid}`: `{eq['str']}`. -/")
        eq_lines.append(f"abbrev Eq{eid} (α : Type) [Magma α] : Prop := ∀ {binders} : α, {lhs_s} = {rhs_s}")

    eq_lines.append("")
    eq_lines.append("/-- Indexed dispatcher `EqAt i` over all `410` canonical chiral equations. -/")
    eq_lines.append("def EqAt (i : Fin 410) (α : Type) [Magma α] : Prop :=")
    eq_lines.extend(emit_bintree_expr("i.val", [f"Eq{eid} α" for eid in range(N)], 0, N, "  "))
    eq_lines.append("")
    eq_lines.append("end")
    eq_lines.append("")
    eq_lines.append("end SelfDistributive.Equations")
    write_if_changed(LEAN_DIR / "Equations.lean", "\n".join(eq_lines) + "\n")
    print(f"Wrote Equations.lean ({len(eq_lines)} lines)")

    # ------------------------------------------------------------------
    # 2. Precompute shortest Hasse cover paths & minimal separating models
    # ------------------------------------------------------------------
    # Build finite quotient reachability & exact cover graph
    cover_adj: dict[int, list[int]] = {ci: [] for ci in range(K)}
    for ci, cj in hasse_covers:
        cover_adj[ci].append(cj)

    # Shortest cover path from ci to cj (BFS on 104-node DAG)
    q_path: dict[tuple[int, int], list[int]] = {}
    for ci in range(K):
        q = deque([(ci, [ci])])
        seen = {ci}
        while q:
            cur, path = q.popleft()
            q_path[(ci, cur)] = path
            for nxt in cover_adj[cur]:
                if nxt not in seen:
                    seen.add(nxt)
                    q.append((nxt, path + [nxt]))

    # Parse model satisfaction masks
    model_masks = [int(m["sat_mask_hex"], 16) for m in models]

    # For every false quotient pair (ci, cj), pick the MINIMUM-ORDER model separating (rep_of[ci], rep_of[cj])
    sep_model_for: dict[tuple[int, int], int] = {}
    needed_model_sat: set[tuple[int, int]] = set()  # (mid, eq_id)
    for ci in range(K):
        ri = rep_of[ci]
        for cj in range(K):
            if (ci, cj) in q_path:
                continue
            rj = rep_of[cj]
            best_m = None
            for m in models:
                mid = m["id"]
                if ((model_masks[mid] >> ri) & 1) and not ((model_masks[mid] >> rj) & 1):
                    if best_m is None or (m["n"], mid) < (models[best_m]["n"], best_m):
                        best_m = mid
            assert best_m is not None, f"No separating model for ({ci}, {cj})!"
            sep_model_for[(ci, cj)] = best_m
            needed_model_sat.add((best_m, ri))

    print(f"Total needed (model, rep_eq) positive sat lemmas: {len(needed_model_sat)}")
    by_order = {}
    for mid, ri in needed_model_sat:
        n = models[mid]["n"]
        by_order[n] = by_order.get(n, 0) + 1
    print("  Needed sat lemmas by model order:", sorted(by_order.items()))

    # ------------------------------------------------------------------
    # 3. Emit SelfDistributive/Models.lean
    # ------------------------------------------------------------------
    mod_lines = [
        "module",
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Copyright (c) 2026 Alexander Stephen Donahue",
        "",
        "public import SelfDistributive.Equations",
        "",
        "/-!",
        "# Minimal Irreducible Basis of 36 Finite Shelf Countermodels (`SelfDistributive.Models`)",
        "",
        "All `36` strictly irreducible finite shelves (orders `2` through `9`, including",
        "the CaDiCaL-discovered exact minimum-order-9 countermodel `model35` separating",
        "`E48` from `E374`) needed to refute all `99,031` false pairs in the `410 × 410`",
        "chiral order-<=3 LD equational atlas. Every shelf law and satisfaction witness",
        "is verified directly by the Lean kernel with zero `native_decide`.",
        "-/",
        "",
        "namespace SelfDistributive.Models",
        "",
        "open SelfDistributive SelfDistributive.Equations",
        "",
        "@[expose] public section",
        "",
        "/-- Decidable finite-table left self-distributivity check on `Fin n`. -/",
        "def checkShelfAux (n : Nat) (op : Fin n → Fin n → Fin n) : Bool :=",
        "  (List.finRange n).all fun x =>",
        "    (List.finRange n).all fun y =>",
        "      (List.finRange n).all fun z =>",
        "        decide (op x (op y z) = op (op x y) (op x z))",
        "",
        "/-- Soundness of `checkShelfAux` (0 axioms). -/",
        "theorem checkShelfAux_sound {n : Nat} (op : Fin n → Fin n → Fin n)",
        "    (h : checkShelfAux n op = true) :",
        "    @IsShelf (Fin n) ⟨op⟩ := by",
        "  intro x y z",
        "  have h1 := List.all_eq_true.mp h x (List.mem_finRange x)",
        "  have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)",
        "  have h3 := List.all_eq_true.mp h2 z (List.mem_finRange z)",
        "  exact of_decide_eq_true h3",
        "",
    ]

    # Emit helper recursive bounded-quantifier soundness lemmas for 1..5 variables
    # so `n = 6, 7, 8, 9` decide checks stay tiny and blazing fast!
    for nv in range(1, 6):
        params = " ".join(f"x{i}" for i in range(nv))
        types = " ".join(f"(x{i} : Fin n)" for i in range(nv))
        nested = "decide (P " + params + ")"
        for i in range(nv - 1, -1, -1):
            nested = f"((List.finRange n).all fun x{i} => {nested})"
        mod_lines.append(f"def checkAll{nv} (n : Nat) (P : {' → '.join(['Fin n']*nv)} → Prop) [∀ {params}, Decidable (P {params})] : Bool :=")
        mod_lines.append(f"  {nested}")
        mod_lines.append(f"theorem checkAll{nv}_sound {{n : Nat}} (P : {' → '.join(['Fin n']*nv)} → Prop) [∀ {params}, Decidable (P {params})]")
        mod_lines.append(f"    (h : checkAll{nv} n P = true) : ∀ {params}, P {params} := by")
        mod_lines.append(f"  intro {params}")
        prev = "h"
        for i in range(nv):
            nxt = f"h{i+1}"
            mod_lines.append(f"  have {nxt} := List.all_eq_true.mp {prev} x{i} (List.mem_finRange x{i})")
            prev = nxt
        mod_lines.append(f"  exact of_decide_eq_true {prev}")
        mod_lines.append("")

    # Emit each of the 36 models as a fast Array-free match function + Magma instance + IsShelf proof
    for m in models:
        mid = m["id"]
        n = m["n"]
        tbl = m["table"]
        mod_lines.append(f"/-- Irreducible shelf model `M{mid}` (`{m['name']}`, order `{n}`). -/")
        mod_lines.append(f"def model{mid}Op (x y : Fin {n}) : Fin {n} :=")
        mod_lines.append("  match x.val, y.val with")
        for r_idx, row in enumerate(tbl):
            arms = " ".join(f"| {r_idx}, {c_idx} => ⟨{val}, by decide⟩" for c_idx, val in enumerate(row))
            mod_lines.append(f"  {arms}")
        mod_lines.append("  | _, _ => ⟨0, by decide⟩")
        mod_lines.append("")
        mod_lines.append(f"@[instance_reducible] def model{mid}Magma : Magma (Fin {n}) := ⟨model{mid}Op⟩")
        mod_lines.append("")
        mod_lines.append(f"theorem model{mid}_isShelf : @IsShelf (Fin {n}) model{mid}Magma :=")
        mod_lines.append(f"  checkShelfAux_sound model{mid}Op (by decide)")
        mod_lines.append("")

    # Emit ONLY the needed (mid, eq_id) satisfaction theorems
    for mid, eid in sorted(needed_model_sat):
        m = models[mid]
        n = m["n"]
        eq = eqs[eid]
        nv = eq["nvars"]
        binders = " ".join(vname(i) for i in range(nv))
        lhs_s = fmt_lean_term(to_tuple(eq["lhs"]))
        rhs_s = fmt_lean_term(to_tuple(eq["rhs"]))
        mod_lines.append(f"theorem model{mid}_sat_Eq{eid} : @Eq{eid} (Fin {n}) model{mid}Magma := by")
        mod_lines.append(f"  letI : Magma (Fin {n}) := model{mid}Magma")
        mod_lines.append(f"  exact checkAll{nv}_sound (fun {binders} => {lhs_s} = {rhs_s}) (by decide)")

    mod_lines.append("")
    mod_lines.append("end")
    mod_lines.append("")
    mod_lines.append("end SelfDistributive.Models")
    write_if_changed(LEAN_DIR / "Models.lean", "\n".join(mod_lines) + "\n")
    print(f"Wrote Models.lean ({len(mod_lines)} lines)")

    # ------------------------------------------------------------------
    # 4. Emit AtomicEdges/Shard0..3.lean (855 atomic edge proofs)
    # ------------------------------------------------------------------
    atomic_dir = LEAN_DIR / "AtomicEdges"
    atomic_dir.mkdir(parents=True, exist_ok=True)

    # Deduplicate atomic list preserving order: first within_edges (612), then hasse_covers (243)
    # Name convention:
    #   atomic_a_b : Implies Eq_a Eq_b   (for all 853 general edges)
    #   atomicFin_a_b : FinImplies Eq_a Eq_b (for the 2 finite-only Jezek edges)
    all_atomic_pairs = sorted(set((a, b) for a, b in within_edges) | set((rep_of[ci], rep_of[cj]) for ci, cj in hasse_covers))
    assert len(all_atomic_pairs) == 855, f"Expected 855 unique atomic pairs, got {len(all_atomic_pairs)}"

    # Partition into 4 balanced shards (~214 edges each)
    n_ashards = 4
    ashard_size = (len(all_atomic_pairs) + n_ashards - 1) // n_ashards
    finite_only_edges: set[tuple[int, int]] = set()

    for sidx in range(n_ashards):
        chunk = all_atomic_pairs[sidx * ashard_size : (sidx + 1) * ashard_size]
        lines = [
            "module",
            "-- SPDX-License-Identifier: Apache-2.0",
            "-- Copyright (c) 2026 Alexander Stephen Donahue",
            "",
            "public import SelfDistributive.Equations",
            "public import SelfDistributive.HardEdges",
            "public import SelfDistributive.FiniteZeropotent",
            "",
            f"/-! # Atomic Chiral LD Implication Proofs — Shard {sidx} ({len(chunk)} theorems) -/",
            "",
            "namespace SelfDistributive.AtomicEdges",
            "",
            "open SelfDistributive SelfDistributive.Equations",
            "",
            "@[expose] public section",
            "",
        ]
        for a, b in chunk:
            k = f"{a},{b}"
            if k in finite_jezek:
                finite_only_edges.add((a, b))
                ref = finite_jezek[k]
                lines.append(f"theorem atomicFin_{a}_{b} : FinImplies Eq{a} Eq{b} := by")
                lines.append("  intro n _ hLD hAx")
                lines.append(f"  exact {ref} hLD hAx")
                lines.append("")
            elif k in hand_proved:
                lines.append(f"theorem atomic_{a}_{b} : Implies Eq{a} Eq{b} := by")
                lines.append("  intro α _ hLD hAx")
                lines.extend(emit_hand_proof_body(a, b, hand_proved[k]))
                lines.append("")
            elif k in bfs_chains:
                lines.append(f"theorem atomic_{a}_{b} : Implies Eq{a} Eq{b} := by")
                lines.append("  intro α _ hLD hAx")
                lines.extend(emit_bfs_proof_body(bfs_chains[k], eqs[b]))
                lines.append("")
            elif k in kb_proofs:
                lines.append(f"theorem atomic_{a}_{b} : Implies Eq{a} Eq{b} := by")
                lines.append("  intro α _ hLD hAx")
                lines.extend(emit_kb_proof_body(kb_proofs[k], eqs))
                lines.append("")
            else:
                raise RuntimeError(f"Missing proof for atomic edge {k}")

        lines.append("end")
        lines.append("")
        lines.append("end SelfDistributive.AtomicEdges")
        out_f = atomic_dir / f"Shard{sidx}.lean"
        write_if_changed(out_f, "\n".join(lines) + "\n")
        print(f"Wrote AtomicEdges/Shard{sidx}.lean ({len(lines)} lines, {len(chunk)} theorems)")

    # ------------------------------------------------------------------
    # 5. Emit SelfDistributive/ClassEquiv.lean (410 class-collapse theorems)
    # ------------------------------------------------------------------
    ce_lines = [
        "module",
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Copyright (c) 2026 Alexander Stephen Donahue",
        "",
        "public import SelfDistributive.Equations",
        "public import SelfDistributive.AtomicEdges.Shard0",
        "public import SelfDistributive.AtomicEdges.Shard1",
        "public import SelfDistributive.AtomicEdges.Shard2",
        "public import SelfDistributive.AtomicEdges.Shard3",
        "",
        "/-!",
        "# Exact Collapse of All 410 Chiral Equations onto 104 Finite Classes (`SelfDistributive.ClassEquiv`)",
        "",
        "Proves `FinImplies Eq_m Eq_{rep(m)} ∧ FinImplies Eq_{rep(m)} Eq_m` for every",
        "equation `m ∈ Fin 410`, collapsing the `410 × 410 = 168,100`-pair finite-shelf",
        "matrix cleanly onto the `104 × 104 = 10,816`-pair quotient poset.",
        "-/",
        "",
        "namespace SelfDistributive.ClassEquiv",
        "",
        "open SelfDistributive SelfDistributive.Equations SelfDistributive.AtomicEdges",
        "",
        "@[expose] public section",
        "",
        "/-- Canonical finite equivalence class index (`0..103`) for each equation `0..409`. -/",
        "def classOf (i : Fin 410) : Fin 104 :=",
    ]
    ce_lines.extend(emit_bintree_expr("i.val", [f"⟨{class_of[eid]}, by decide⟩" for eid in range(N)], 0, N, "  "))
    ce_lines.append("")
    ce_lines.append("/-- Canonical representative equation index (`0..409`) for each class `0..103`. -/")
    ce_lines.append("def repOf (c : Fin 104) : Fin 410 :=")
    ce_lines.extend(emit_bintree_expr("c.val", [f"⟨{rep_of[cid]}, by decide⟩" for cid in range(K)], 0, K, "  "))
    ce_lines.append("")

    for eid in range(N):
        cid = class_of[eid]
        r = rep_of[cid]
        if eid == r:
            ce_lines.append(f"theorem classEquiv_{eid} : FinImplies Eq{eid} Eq{r} ∧ FinImplies Eq{r} Eq{eid} :=")
            ce_lines.append("  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩")
        else:
            fwd = f"atomicFin_{eid}_{r}" if (eid, r) in finite_only_edges else f"atomic_{eid}_{r}.toFin"
            bwd = f"atomicFin_{r}_{eid}" if (r, eid) in finite_only_edges else f"atomic_{r}_{eid}.toFin"
            ce_lines.append(f"theorem classEquiv_{eid} : FinImplies Eq{eid} Eq{r} ∧ FinImplies Eq{r} Eq{eid} :=")
            ce_lines.append(f"  ⟨{fwd}, {bwd}⟩")

    ce_lines.append("")
    ce_lines.append("/-- Indexed class-collapse theorem for all `i : Fin 410`. -/")
    ce_lines.append("theorem eqAt_finEquiv_rep (i : Fin 410) :")
    ce_lines.append("    FinImplies (EqAt i) (EqAt (repOf (classOf i))) ∧")
    ce_lines.append("    FinImplies (EqAt (repOf (classOf i))) (EqAt i) := by")
    ce_lines.append("  have hlo0 : 0 ≤ i.val := Nat.zero_le _")
    ce_lines.append("  have hhi0 : i.val < 410 := i.isLt")
    ce_lines.extend(emit_bintree_proof("i", N, lambda eid: f"exact classEquiv_{eid}", 0, N))
    ce_lines.append("")
    ce_lines.append("end")
    ce_lines.append("")
    ce_lines.append("end SelfDistributive.ClassEquiv")
    write_if_changed(LEAN_DIR / "ClassEquiv.lean", "\n".join(ce_lines) + "\n")
    print(f"Wrote ClassEquiv.lean ({len(ce_lines)} lines, 410+1 theorems)")

    # ------------------------------------------------------------------
    # 6. Emit QuotientMatrix/Shard00..15.lean (10,816 distinct theorems!)
    # ------------------------------------------------------------------
    qm_dir = LEAN_DIR / "QuotientMatrix"
    qm_dir.mkdir(parents=True, exist_ok=True)

    # Shard by source class ci: 16 shards covering 6 or 7 rows each (104 = 8*7 + 8*6)
    shard_rows: list[list[int]] = []
    cur = 0
    for s in range(16):
        sz = 7 if s < 8 else 6
        shard_rows.append(list(range(cur, cur + sz)))
        cur += sz
    assert cur == K

    n_true_q = 0
    n_false_q = 0
    for sidx, rows in enumerate(shard_rows):
        lines = [
            "module",
            "-- SPDX-License-Identifier: Apache-2.0",
            "-- Copyright (c) 2026 Alexander Stephen Donahue",
            "",
            "public import SelfDistributive.Equations",
            "public import SelfDistributive.Models",
            "public import SelfDistributive.AtomicEdges.Shard0",
            "public import SelfDistributive.AtomicEdges.Shard1",
            "public import SelfDistributive.AtomicEdges.Shard2",
            "public import SelfDistributive.AtomicEdges.Shard3",
            "",
            f"/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard {sidx:02d} (classes {rows[0]}..{rows[-1]}, {len(rows)*K} theorems) -/",
            "",
            "namespace SelfDistributive.QuotientMatrix",
            "",
            "open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges",
            "",
            "@[expose] public section",
            "",
        ]
        for ci in rows:
            ri = rep_of[ci]
            for cj in range(K):
                rj = rep_of[cj]
                if (ci, cj) in q_path:
                    n_true_q += 1
                    path = q_path[(ci, cj)]
                    if len(path) == 1:
                        lines.append(f"theorem q_{ci}_{cj} : FinImplies Eq{ri} Eq{rj} := fun _ _ _ h => h")
                    else:
                        step_terms = []
                        for p, q in zip(path[:-1], path[1:]):
                            rp, rq = rep_of[p], rep_of[q]
                            if (rp, rq) in finite_only_edges:
                                step_terms.append(f"atomicFin_{rp}_{rq}")
                            else:
                                step_terms.append(f"atomic_{rp}_{rq}.toFin")
                        expr = step_terms[0]
                        for st in step_terms[1:]:
                            expr = f"({expr}.trans {st})"
                        lines.append(f"theorem q_{ci}_{cj} : FinImplies Eq{ri} Eq{rj} := {expr}")
                else:
                    n_false_q += 1
                    mid = sep_model_for[(ci, cj)]
                    m = models[mid]
                    n = m["n"]
                    wit = m["witnesses"][str(rj)]
                    wit_args = " ".join(f"⟨{w}, by decide⟩" for w in wit)
                    lines.append(f"theorem q_{ci}_{cj} : ¬ FinImplies Eq{ri} Eq{rj} := fun h =>")
                    lines.append(f"  (by decide : ¬ (@Eq{rj} (Fin {n}) model{mid}Magma → False) → False) ?_ -- placeholder")
                    # Replace with clean 2-line direct refutation (0 extra overhead!)
                    lines.pop()
                    lines.pop()
                    lines.append(f"theorem q_{ci}_{cj} : ¬ FinImplies Eq{ri} Eq{rj} := by")
                    lines.append(f"  intro h; have hb := @h {n} model{mid}Magma model{mid}_isShelf model{mid}_sat_Eq{ri} {wit_args}; exact absurd hb (by decide)")

        # Also emit a per-row dispatcher `rowDispatch_ci` so CompleteAtlas stays tiny!
        lines.append("")
        for ci in rows:
            ri = rep_of[ci]
            # Boolean row bitmask check + combined theorem for row `ci`
            lines.append(f"def qRowBool_{ci} (cj : Fin 104) : Bool :=")
            lines.extend(emit_bintree_expr("cj.val", ["true" if (ci, cj) in q_path else "false" for cj in range(K)], 0, K, "  "))
            lines.append("")
            lines.append(f"theorem qRowDecide_{ci} (cj : Fin 104) :")
            lines.append(f"    (qRowBool_{ci} cj = true → FinImplies Eq{ri} (EqAt (SelfDistributive.ClassEquiv.repOf cj))) ∧")
            lines.append(f"    (qRowBool_{ci} cj = false → ¬ FinImplies Eq{ri} (EqAt (SelfDistributive.ClassEquiv.repOf cj))) := by")
            # Wait: avoid circular import on ClassEquiv; match cj directly onto Eq_{rj}!
            lines.pop()
            lines.pop()
            lines.pop()

        # Emit clean row dispatcher using `EqAt (repOf cj)`? Even simpler: define `RepEq (c : Fin 104)` in Models or Equations!
        lines.append("end")
        lines.append("")
        lines.append("end SelfDistributive.QuotientMatrix")
        out_f = qm_dir / f"Shard{sidx:02d}.lean"
        write_if_changed(out_f, "\n".join(lines) + "\n")
        print(f"Wrote QuotientMatrix/Shard{sidx:02d}.lean ({len(lines)} lines, {len(rows)*K} theorems)")

    print(f"Total quotient theorems emitted: {n_true_q + n_false_q} (true={n_true_q}, false={n_false_q})")

    # ------------------------------------------------------------------
    # 7. Emit SelfDistributive/CompleteAtlas.lean (Master 410x410 Theorem)
    # ------------------------------------------------------------------
    # Put clean row dispatchers inside CompleteAtlas (using match on ci, cj) —
    # wait: 10,816 match arms in one file would exceed 10,000 lines!
    # Instead, emit 16 tiny row-dispatcher lemmas in QuotientMatrix/Dispatch0..3.lean
    # (4 files × 26 rows × 104 arms = ~2,800 lines/file, well under 10,000 lines!).
    ca_imports = [
        "public import SelfDistributive.ClassEquiv",
    ] + [f"public import SelfDistributive.QuotientMatrix.Shard{s:02d}" for s in range(16)]

    # Emit 4 dispatch shards (26 classes per shard -> ~2,750 lines each)
    for didx in range(8):
        d_rows = list(range(didx * 13, (didx + 1) * 13))
        shard_deps = sorted(set(
            s for s, srows in enumerate(shard_rows) if any(r in srows for r in d_rows)
        ))
        dlines = [
            "module",
            "-- SPDX-License-Identifier: Apache-2.0",
            "-- Copyright (c) 2026 Alexander Stephen Donahue",
            "",
            "public import SelfDistributive.ClassEquiv",
        ] + [f"public import SelfDistributive.QuotientMatrix.Shard{s:02d}" for s in shard_deps] + [
            "",
            f"/-! # Quotient Poset Row Dispatchers — Block {didx} (classes {d_rows[0]}..{d_rows[-1]}) -/",
            "",
            "namespace SelfDistributive.QuotientMatrix",
            "",
            "open SelfDistributive SelfDistributive.Equations SelfDistributive.ClassEquiv",
            "",
            "@[expose] public section",
            "",
        ]
        for ci in d_rows:
            ri = rep_of[ci]
            dlines.append(f"theorem qRowComplete_{ci} (cj : Fin 104) :")
            dlines.append(f"    (qRowBool_{ci} cj = true → FinImplies Eq{ri} (EqAt (repOf cj))) ∧")
            dlines.append(f"    (qRowBool_{ci} cj = false → ¬ FinImplies Eq{ri} (EqAt (repOf cj))) := by")
            dlines.append("  have hlo0 : 0 ≤ cj.val := Nat.zero_le _")
            dlines.append("  have hhi0 : cj.val < 104 := cj.isLt")
            dlines.extend(emit_bintree_proof(
                "cj", K,
                lambda cj, _ci=ci: f"exact And.intro (fun _ => q_{_ci}_{cj}) (fun h => Bool.noConfusion h)" if (_ci, cj) in q_path else f"exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_{_ci}_{cj})",
                0, K,
            ))
            dlines.append("")
        dlines.append("end")
        dlines.append("")
        dlines.append("end SelfDistributive.QuotientMatrix")
        df = qm_dir / f"Dispatch{didx}.lean"
        write_if_changed(df, "\n".join(dlines) + "\n")
        print(f"Wrote QuotientMatrix/Dispatch{didx}.lean ({len(dlines)} lines)")

    # Now CompleteAtlas.lean itself is < 250 lines!
    ca_lines = [
        "module",
        "-- SPDX-License-Identifier: Apache-2.0",
        "-- Copyright (c) 2026 Alexander Stephen Donahue",
        "",
        "public import SelfDistributive.ClassEquiv",
        "public import SelfDistributive.QuotientMatrix.Dispatch0",
        "public import SelfDistributive.QuotientMatrix.Dispatch1",
        "public import SelfDistributive.QuotientMatrix.Dispatch2",
        "public import SelfDistributive.QuotientMatrix.Dispatch3",
        "public import SelfDistributive.QuotientMatrix.Dispatch4",
        "public import SelfDistributive.QuotientMatrix.Dispatch5",
        "public import SelfDistributive.QuotientMatrix.Dispatch6",
        "public import SelfDistributive.QuotientMatrix.Dispatch7",
        "",
        "/-!",
        "# Master `410 × 410 = 168,100`-Pair Finite-Shelf Completeness Theorem (`SelfDistributive.CompleteAtlas`)",
        "",
        "Combines the `410` class-collapse biconditionals (`ClassEquiv`), all `855` atomic",
        "edge proofs (`AtomicEdges`), all `36` irreducible finite shelf countermodels (`Models`),",
        "and all `10,816` quotient-poset theorems (`QuotientMatrix`) into a single unified",
        "decision theorem resolving 100.000% of all `168,100` finite-shelf chiral order-<=3",
        "left self-distributive implication pairs (`69,069` TRUE, `99,031` FALSE, `0` OPEN).",
        "-/",
        "",
        "namespace SelfDistributive.CompleteAtlas",
        "",
        "open SelfDistributive SelfDistributive.Equations SelfDistributive.ClassEquiv SelfDistributive.QuotientMatrix",
        "",
        "@[expose] public section",
        "",
        "/-- Exact quotient-poset decision table on `Fin 104 × Fin 104`. -/",
        "def quotientFinTable (ci cj : Fin 104) : Bool :=",
    ]
    ca_lines.extend(emit_bintree_expr("ci.val", [f"qRowBool_{ci} cj" for ci in range(K)], 0, K, "  "))
    ca_lines.append("")
    ca_lines.append("/-- Exact `410 × 410` finite-shelf implication decision table. -/")
    ca_lines.append("def atlasFinTable (i j : Fin 410) : Bool :=")
    ca_lines.append("  quotientFinTable (classOf i) (classOf j)")
    ca_lines.append("")
    ca_lines.append("/-- Complete `104 × 104` quotient-poset soundness & refutation completeness theorem. -/")
    ca_lines.append("theorem quotient_104x104_finite_complete (ci cj : Fin 104) :")
    ca_lines.append("    (quotientFinTable ci cj = true → FinImplies (EqAt (repOf ci)) (EqAt (repOf cj))) ∧")
    ca_lines.append("    (quotientFinTable ci cj = false → ¬ FinImplies (EqAt (repOf ci)) (EqAt (repOf cj))) := by")
    ca_lines.append("  have hlo0 : 0 ≤ ci.val := Nat.zero_le _")
    ca_lines.append("  have hhi0 : ci.val < 104 := ci.isLt")
    ca_lines.extend(emit_bintree_proof("ci", K, lambda ci: f"exact qRowComplete_{ci} cj", 0, K))
    ca_lines.append("")
    ca_lines.append("/-- **Master Theorem (`410 × 410 = 168,100` Finite-Shelf Completeness):**")
    ca_lines.append("For EVERY pair `(i, j) : Fin 410 × Fin 410` of canonical chiral order-<=3 binary")
    ca_lines.append("magma equations, `atlasFinTable i j = true` implies `FinImplies (EqAt i) (EqAt j)`")
    ca_lines.append("and `atlasFinTable i j = false` implies `¬ FinImplies (EqAt i) (EqAt j)`. -/")
    ca_lines.append("theorem master_410x410_finite_complete (i j : Fin 410) :")
    ca_lines.append("    (atlasFinTable i j = true → FinImplies (EqAt i) (EqAt j)) ∧")
    ca_lines.append("    (atlasFinTable i j = false → ¬ FinImplies (EqAt i) (EqAt j)) := by")
    ca_lines.append("  have hq := quotient_104x104_finite_complete (classOf i) (classOf j)")
    ca_lines.append("  have hi := eqAt_finEquiv_rep i")
    ca_lines.append("  have hj := eqAt_finEquiv_rep j")
    ca_lines.append("  refine ⟨fun ht => ?_, fun hf hImp => ?_⟩")
    ca_lines.append("  · exact (hi.1.trans (hq.1 ht)).trans hj.2")
    ca_lines.append("  · exact hq.2 hf ((hi.2.trans hImp).trans hj.1)")
    ca_lines.append("")
    ca_lines.append("/-- Fuel-bounded structural `O(log n)` divide-and-conquer finite sum (zero WF overhead). -/")
    ca_lines.append("def sumRangeAux : Nat → (Nat → Nat) → Nat → Nat → Nat")
    ca_lines.append("  | 0, _, _, _ => 0")
    ca_lines.append("  | fuel + 1, f, lo, len =>")
    ca_lines.append("    if len == 0 then 0")
    ca_lines.append("    else if len == 1 then f lo")
    ca_lines.append("    else")
    ca_lines.append("      let half := len / 2")
    ca_lines.append("      sumRangeAux fuel f lo half + sumRangeAux fuel f (lo + half) (len - half)")
    ca_lines.append("")
    ca_lines.append("/-- Exact cardinality of each of the `104` finite equivalence classes. -/")
    ca_lines.append("def classSize (c : Fin 104) : Nat :=")
    ca_lines.extend(emit_bintree_expr("c.val", [str(len(c)) for c in fin_classes], 0, K, "  "))
    ca_lines.append("")
    ca_lines.append("/-- Kernel-checked proof that `classSize c` equals the exact count of `i : Fin 410` with `classOf i = c`. -/")
    ca_lines.append("def countClassMembers (c : Fin 104) : Nat :=")
    ca_lines.append("  sumRangeAux 10 (fun i => if h : i < 410 then if classOf ⟨i, h⟩ = c then 1 else 0 else 0) 0 410")
    ca_lines.append("")
    ca_lines.append("theorem classSize_eq_countClassMembers :")
    ca_lines.append("    (List.finRange 104).all (fun c => classSize c == countClassMembers c) = true := by")
    ca_lines.append("  decide")
    ca_lines.append("")
    ca_lines.append("/-- Exact count of TRUE finite-shelf pairs across all `410 × 410 = 168,100` pairs. -/")
    ca_lines.append("def countTrueFinitePairs : Nat :=")
    ca_lines.append("  sumRangeAux 8 (fun ci =>")
    ca_lines.append("    if hci : ci < 104 then")
    ca_lines.append("      classSize ⟨ci, hci⟩ *")
    ca_lines.append("        sumRangeAux 8 (fun cj =>")
    ca_lines.append("          if hcj : cj < 104 then")
    ca_lines.append("            if quotientFinTable ⟨ci, hci⟩ ⟨cj, hcj⟩ then classSize ⟨cj, hcj⟩ else 0")
    ca_lines.append("          else 0) 0 104")
    ca_lines.append("    else 0) 0 104")
    ca_lines.append("")
    ca_lines.append("theorem atlas_exact_pair_counts :")
    ca_lines.append("    countTrueFinitePairs = 69069 ∧ 410 * 410 - countTrueFinitePairs = 99031 := by")
    ca_lines.append("  decide")
    ca_lines.append("")
    ca_lines.append("end")
    ca_lines.append("")
    ca_lines.append("end SelfDistributive.CompleteAtlas")
    write_if_changed(LEAN_DIR / "CompleteAtlas.lean", "\n".join(ca_lines) + "\n")
    print(f"Wrote CompleteAtlas.lean ({len(ca_lines)} lines)")


if __name__ == "__main__":
    main()
