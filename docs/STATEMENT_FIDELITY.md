<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Statement Fidelity Audit (`docs/STATEMENT_FIDELITY.md`)

This audit verifies 1-to-1 correspondence between every mathematical statement in `paper/main.tex`, its formal Lean 4.35.0 specification in `lean/Challenge.lean` / `lean/PalomarChallenge.lean`, and its literal textbook definition:

| Paper Reference | Formal Lean Identifier | Literal Textbook Fidelity Check |
|---|---|---|
| Equation (LD) | `SelfDistributive.IsShelf` | `∀ x y z : α, x ▷ (y ▷ z) = (x ▷ y) ▷ (x ▷ z)` — exact match |
| Theorem 2.2 (410×410 Atlas) | `Palomar.track1_complete_finite_atlas`, `CompleteAtlas.master_410x410_finite_complete` | Quantifies over ALL `(i, j) : Fin 410 × Fin 410` mapping literally to `Eq0..Eq409`; exact verified counts `69069` & `99031` |
| Section 2.3 ($E_{48} \nimpfin E_{374}$) | `Palomar.track1_e48_not_implies_e374` | `Eq48 : ∀ x y, x = x ▷ (x ▷ (y ▷ x))`, `Eq374 : ∀ x y, x ▷ y = (x ▷ x) ▷ y` — exact match |
| Theorem 3.2 (Odd Bad Laver) | `BadLaver.badLaver_odd_not_ld` | Standard zero-indexed Laver recursion; explicit triple `(n - 3, n - 1, 0)` for all odd `n ≥ 3` |
| Theorem 3.3 (Mod Homomorphism) | `BadLaver.badLaver_mod_hom` | Explicit necessary hypothesis `IsRowComplete q` (`∀ a < q, badLaver q a (q - 1) = q - 1`) |
| Theorem 3.5 (2-Adic Tail Transfer) | `BadLaver.badLaver_2adic_tail_exact_ld` | Exact LD on all `x ≥ (m - 2) * q` and all `y, z < m * q`, yielding `f(mq) ≥ 2/m` |
| Theorem 4.1 (QYBE & Skew Left Braces) | `Palomar.track3_yang_baxter_and_minimal_non_medial` | Exact Drinfeld QYBE braid equation on `α × α × α` and Guarnieri–Vendramin skew left brace axioms (`[]` zero axioms) |
| Proposition 4.2 (Minimal Non-Medial $Q_4$) | `FiniteZeropotent.nonMedialQ4_isQuandle_not_medial` | `IsQuandle ∧ IsInvolutoryKei ∧ ¬IsMedial` on `Fin 4` (`[]` zero axioms) |
| Theorem 5.1 (Generalized Ježek) | `FiniteZeropotent.jezek_finite_e316_implies_3trivial` | `IsShelf (Fin n) → (∀ x y z, x ▷ x = y ▷ (y ▷ z)) → ∀ x a b c, x ▷ x = a ▷ (b ▷ c)` |
| Theorem 6.1 & 6.2 ($E_{677} \to E_{255}$) | `Palomar.track5_equation677_bridge`, `Equation677.ld_e677_implies_e255`, `Equation677.reduction_finite_e677_to_e255` | Literal ETP/FormalConjectures equations `E677: x = y ▷ (x ▷ ((y ▷ x) ▷ y))` and `E255: x = ((x ▷ x) ▷ x) ▷ x` |

`PalomarChallenge.lean` and `PalomarSolution.lean` declare all 6 headline theorem signatures verbatim (verified programmatically by `scripts/verify_six_kernels.py`).
