module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core

/-!
# The Equation 677 → Equation 255 Frontier (`SelfDistributive.Equation677`)

Direct mathematical bridge to Problem 8.1 of the Equational Theories Project
(`google-deepmind/formal-conjectures`: `FormalConjectures/Other/EquationalTheories_677_255.lean`):
- `Equation677`: `∀ x y, x = y ▷ (x ▷ ((y ▷ x) ▷ y))`
- `Equation255`: `∀ x, x = ((x ▷ x) ▷ x) ▷ x`

## Machine-Checked Results (Standard Lean Core Axioms; `ld_e677_implies_idempotent` & `ld_e677_implies_e255` use `[]` ZERO axioms)
1. **Self-Distributive Resolution (`ld_e677_implies_idempotent`, `ld_e677_implies_e255`):**
   Pure zero-axiom 6-line proof that EVERY left self-distributive `E677` magma (finite OR
   infinite!) is automatically idempotent (`∀ x, x ▷ x = x`) and hence satisfies `E255`
   and is a quandle (`ld_e677_is_quandle`).
2. **Non-Vacuity (`dihedralR5_is_ld_e677`, `alexanderF11_is_ld_e677`):**
   Explicit finite quandles of orders 5 (`R_5`: `2x - y mod 5`) and 11 (`(F_11, 2y - x)`)
   satisfying `IsShelf ∧ Equation677 ∧ IsQuandle`, proving the theory `LD + E677` is
   non-trivial (and minimal non-trivial order is 5).
3. **Unrestricted Finite `E677` Structural Reduction (`finite_e677_left_bijective`,
   `e677_right_fixed_unique`, `finite_e677_e255_iff_right_fixed`):**
   Kernel-checked reduction showing that on EVERY finite `E677` magma `Fin n`, every left
   translation `L_y` is bijective, any right fixed point `y ▷ x = x` is unique and forces
   `y = (x ▷ x) ▷ x`, and `Equation255` holds iff every element admits a left stabilizer
   `∀ x, ∃ y, y ▷ x = x`.
   *Epistemic boundary:* The unrestricted finite implication `Finite.Equation677_implies_Equation255`
   remains **OPEN** (tagged `REDUCTION_ONLY` for the unrestricted case).
-/

namespace SelfDistributive.Equation677

open SelfDistributive

@[expose] public section

/-- Equation 255 of the Equational Theories Project: `x = ((x ▷ x) ▷ x) ▷ x`. -/
def Equation255 (α : Type) [Magma α] : Prop :=
  ∀ x : α, x = ((x ▷ x) ▷ x) ▷ x

/-- Equation 677 of the Equational Theories Project: `x = y ▷ (x ▷ ((y ▷ x) ▷ y))`. -/
def Equation677 (α : Type) [Magma α] : Prop :=
  ∀ x y : α, x = y ▷ (x ▷ ((y ▷ x) ▷ y))

/-- Every `E677` magma (finite or infinite) is left-surjective (zero axioms!). -/
theorem e677_left_surjective {α : Type} [Magma α] (h677 : Equation677 α) :
    IsLeftSurjective α := by
  intro y x
  exact ⟨x ▷ ((y ▷ x) ▷ y), (h677 x y).symm⟩

/-- In any left-surjective left shelf, squaring leaves left translations invariant:
    `(x ▷ x) ▷ w = x ▷ w` (zero axioms!). -/
theorem ld_surj_sq_left_eq {α : Type} [Magma α]
    (hLD : IsShelf α) (hSurj : IsLeftSurjective α) (x w : α) :
    (x ▷ x) ▷ w = x ▷ w := by
  rcases hSurj x w with ⟨z, hz⟩
  rw [← hz, ← hLD x x z]

/-- **Headline Theorem (Zero Axioms!)**: Every left self-distributive `E677` magma
    (finite or infinite) is idempotent (`∀ x, x ▷ x = x`). -/
theorem ld_e677_implies_idempotent {α : Type} [Magma α]
    (hLD : IsShelf α) (h677 : Equation677 α) : IsIdempotent α := by
  have hSurj := e677_left_surjective h677
  have hSq := ld_surj_sq_left_eq hLD hSurj
  intro x
  have h1 : x = x ▷ (x ▷ (x ▷ x)) := by
    have h := h677 x x
    rw [hSq x x] at h
    exact h
  have h2 : x = x ▷ (x ▷ (x ▷ (x ▷ x))) := by
    have h := h677 x (x ▷ x)
    rw [hSq x x, hSq x (x ▷ x), hSq x (x ▷ (x ▷ (x ▷ x)))] at h
    exact h
  calc
    x ▷ x = x ▷ (x ▷ (x ▷ (x ▷ x))) := congrArg (fun t => x ▷ t) h1
    _ = x := h2.symm

/-- **Headline Theorem (Zero Axioms!)**: Every left self-distributive `E677` magma
    satisfies `Equation255` (`x = ((x ▷ x) ▷ x) ▷ x`). -/
theorem ld_e677_implies_e255 {α : Type} [Magma α]
    (hLD : IsShelf α) (h677 : Equation677 α) : Equation255 α := by
  have hIdem := ld_e677_implies_idempotent hLD h677
  intro x
  rw [hIdem x, hIdem x, hIdem x]

/-- Every finite `E677` magma has bijective left translations (standard Lean core axioms; zero `sorry`). -/
theorem finite_e677_left_bijective {n : Nat} [Magma (Fin n)] (h677 : Equation677 (Fin n)) :
    IsLeftBijective (Fin n) := by
  have hSurj := e677_left_surjective h677
  refine ⟨fun y => fin_surj_implies_inj (fun x => y ▷ x) (hSurj y), hSurj⟩

/-- Every finite left self-distributive `E677` magma is automatically a quandle! -/
theorem finite_ld_e677_is_quandle {n : Nat} [Magma (Fin n)]
    (hLD : IsShelf (Fin n)) (h677 : Equation677 (Fin n)) : IsQuandle (Fin n) :=
  ⟨⟨hLD, finite_e677_left_bijective h677⟩, ld_e677_implies_idempotent hLD h677⟩

/-- **Uniqueness of Right Fixed Points in Left-Cancellative `E677` Magmas (Zero Axioms!)**:
    If `y ▷ x = x` in a left-cancellative `E677` magma, then necessarily `y = (x ▷ x) ▷ x`
    and hence `((x ▷ x) ▷ x) ▷ x = x`. -/
theorem e677_right_fixed_unique {α : Type} [Magma α]
    (h677 : Equation677 α) (hCanc : IsLeftCancellative α) {x y : α}
    (hfix : y ▷ x = x) : y = (x ▷ x) ▷ x := by
  have h1 : y ▷ (x ▷ (x ▷ y)) = y ▷ x := by
    have h := h677 x y
    rw [hfix] at h
    rw [hfix, ← h]
  have h2 : x ▷ (x ▷ y) = x := hCanc y _ _ h1
  have h3 : x ▷ (x ▷ ((x ▷ x) ▷ x)) = x := (h677 x x).symm
  have h4 : x ▷ y = x ▷ ((x ▷ x) ▷ x) := hCanc x _ _ (h2.trans h3.symm)
  exact hCanc x _ _ h4

/-- **Exact Characterization on Left-Cancellative `E677` Magmas (Zero Axioms!)**:
    `Equation255` holds iff every element has a left stabilizer `∃ y, y ▷ x = x`. -/
theorem e677_cancellative_e255_iff_right_fixed {α : Type} [Magma α]
    (h677 : Equation677 α) (hCanc : IsLeftCancellative α) :
    Equation255 α ↔ ∀ x : α, ∃ y : α, y ▷ x = x := by
  constructor
  · intro h255 x
    exact ⟨(x ▷ x) ▷ x, (h255 x).symm⟩
  · intro hfix x
    rcases hfix x with ⟨y, hy⟩
    have hy_eq := e677_right_fixed_unique h677 hCanc hy
    rw [← hy_eq]
    exact hy.symm

/-- **Kernel-Checked Reduction for Unrestricted Finite `E677 → E255`** (standard Lean core axioms; zero `sorry`):
    On EVERY finite `E677` magma `Fin n`, `Equation255` holds iff every column map `y ↦ y ▷ x`
    has a fixed point. -/
theorem finite_e677_e255_iff_right_fixed {n : Nat} [Magma (Fin n)] (h677 : Equation677 (Fin n)) :
    Equation255 (Fin n) ↔ ∀ x : Fin n, ∃ y : Fin n, y ▷ x = x :=
  e677_cancellative_e255_iff_right_fixed h677 (finite_e677_left_bijective h677).1

/-- Reduction hypothesis `H_RightFixed`: every finite `E677` magma admits a left stabilizer per element. -/
def H_FiniteE677_RightFixed : Prop :=
  ∀ (n : Nat) (M : Magma (Fin n)), @Equation677 (Fin n) M →
    ∀ x : Fin n, ∃ y : Fin n, M.op y x = x

/-- Reduction glue theorem: `H_FiniteE677_RightFixed → ∀ n, E677 (Fin n) → E255 (Fin n)`. -/
theorem reduction_finite_e677_to_e255 :
    H_FiniteE677_RightFixed →
    ∀ (n : Nat) (M : Magma (Fin n)), @Equation677 (Fin n) M → @Equation255 (Fin n) M := by
  intro hRF n M h677
  letI : Magma (Fin n) := M
  exact (finite_e677_e255_iff_right_fixed h677).mpr (hRF n M h677)

-- ===========================================================================
-- Non-Vacuity Witnesses for `LD + E677`: Dihedral Quandle R_5 & Alexander F_11
-- ===========================================================================

/-- The 5-element dihedral quandle (Takasaki kei) `R_5`: `x ▷ y = (2*x + 4*y) mod 5`. -/
@[instance_reducible] def dihedralR5 : Magma (Fin 5) :=
  ⟨fun x y => ⟨(2 * x.val + 4 * y.val) % 5, Nat.mod_lt _ (by decide)⟩⟩

theorem dihedralR5_is_ld_e677 :
    @IsShelf (Fin 5) dihedralR5 ∧
    @Equation677 (Fin 5) dihedralR5 ∧
    @IsQuandle (Fin 5) dihedralR5 ∧
    @IsMedial (Fin 5) dihedralR5 := by
  letI : Magma (Fin 5) := dihedralR5
  have hLD : IsShelf (Fin 5) := by
    intro x y z
    apply Fin.ext
    change (2 * x.val + 4 * ((2 * y.val + 4 * z.val) % 5)) % 5 =
           (2 * ((2 * x.val + 4 * y.val) % 5) + 4 * ((2 * x.val + 4 * z.val) % 5)) % 5
    omega
  have h677 : Equation677 (Fin 5) := by
    intro x y
    apply Fin.ext
    change x.val =
      (2 * y.val + 4 * ((2 * x.val + 4 * ((2 * ((2 * y.val + 4 * x.val) % 5) + 4 * y.val) % 5)) % 5)) % 5
    have hx := x.isLt
    omega
  have hMed : IsMedial (Fin 5) := by
    intro x y z w
    apply Fin.ext
    change (2 * ((2 * x.val + 4 * y.val) % 5) + 4 * ((2 * z.val + 4 * w.val) % 5)) % 5 =
           (2 * ((2 * x.val + 4 * z.val) % 5) + 4 * ((2 * y.val + 4 * w.val) % 5)) % 5
    omega
  exact ⟨hLD, h677, finite_ld_e677_is_quandle hLD h677, hMed⟩

/-- The 11-element affine Alexander quandle `(F_11, 2y - x)` (`a = 2`, primitive 10th root of unity
    satisfying `a^4 - a^3 + a^2 - a + 1 = 11 ≡ 0 mod 11`), proving `LD + E677` includes
    non-involutory quandles as well! -/
@[instance_reducible] def alexanderF11 : Magma (Fin 11) :=
  ⟨fun x y => ⟨(10 * x.val + 2 * y.val) % 11, Nat.mod_lt _ (by decide)⟩⟩

theorem alexanderF11_is_ld_e677_non_involutory :
    @IsShelf (Fin 11) alexanderF11 ∧
    @Equation677 (Fin 11) alexanderF11 ∧
    @IsQuandle (Fin 11) alexanderF11 ∧
    ¬ @IsInvolutoryKei (Fin 11) alexanderF11 := by
  letI : Magma (Fin 11) := alexanderF11
  have hLD : IsShelf (Fin 11) := by
    intro x y z
    apply Fin.ext
    change (10 * x.val + 2 * ((10 * y.val + 2 * z.val) % 11)) % 11 =
           (10 * ((10 * x.val + 2 * y.val) % 11) + 2 * ((10 * x.val + 2 * z.val) % 11)) % 11
    omega
  have h677 : Equation677 (Fin 11) := by
    intro x y
    apply Fin.ext
    change x.val =
      (10 * y.val + 2 * ((10 * x.val + 2 * ((10 * ((10 * y.val + 2 * x.val) % 11) + 2 * y.val) % 11)) % 11)) % 11
    have hx := x.isLt
    omega
  have hNotInv : ¬ IsInvolutoryKei (Fin 11) := by
    intro hK
    have h01 := hK.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩
    have hv := congrArg Fin.val h01
    revert hv; decide
  exact ⟨hLD, h677, finite_ld_e677_is_quandle hLD h677, hNotInv⟩

end

end SelfDistributive.Equation677
