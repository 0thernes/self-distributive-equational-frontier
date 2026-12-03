module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core
public import SelfDistributive.Equation677
public import SelfDistributive.BadLaver
public import SelfDistributive.FiniteZeropotent
public import SelfDistributive.CompleteAtlas

/-!
# Adversarial & False-Variant Refutation Suite (`SelfDistributive.AdversarialTests`)

Kernel-checked refutations of plausible-looking false strengthenings across all
five tracks, confirming that our hypotheses are sharp and cannot be dropped:
1. `E48 ⟹_fin E374` is FALSE (refuted by exact minimum order-9 shelf `model35`).
2. `LD ⟹ RD` (chirality symmetry) is FALSE (refuted by classical Laver table `A_2` at `(0, 1, 0)`).
3. Odd Bad Laver tables `S_3`, `S_5`, `S_7` all fail left self-distributivity.
4. `IsInvolutoryKei ⟹ IsMedial` is FALSE (refuted by order-4 `nonMedialQ4Magma`).
5. Dropping finiteness breaks left-retraction-to-rack (`Nat` shift) and
   left-cancellative-spindle-to-quandle (`Int` dyadic).
6. `LD` alone does NOT imply `Equation677` (`laverA2`), and `LD + Equation677`
   does NOT imply `IsInvolutoryKei` (`alexanderF11`).
7. `E367` (`x ▷ x = (y ▷ y) ▷ y`) does NOT imply `E40` (`x ▷ x = y ▷ z`).
-/

namespace SelfDistributive.AdversarialTests

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models
open SelfDistributive.BadLaver SelfDistributive.Equation677 SelfDistributive.FiniteZeropotent

@[expose] public section

/-- Adversarial Test 1: `E48 ⟹_fin E374` is FALSE (exact minimum order `n = 9`). -/
theorem refute_e48_implies_e374 : ¬ FinImplies Eq48 Eq374 := by
  intro h
  have h374 := @h 9 model35Magma model35_isShelf model35_sat_Eq48
  have hw := h374 ⟨1, by decide⟩ ⟨3, by decide⟩
  exact absurd hw (by decide)

/-- Adversarial Test 2: Left self-distributivity does NOT imply right self-distributivity
(`A_2` is a 4-element left shelf that fails right distributivity at `(0, 1, 0)`). -/
theorem refute_ld_implies_rd :
    @IsShelf (Fin 4) (laverMagma 4) ∧ ¬ @IsRightShelf (Fin 4) (laverMagma 4) := by
  refine ⟨laverA2_isShelf, ?_⟩
  intro hRD
  have h := hRD ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩
  exact absurd h (by decide)

/-- Adversarial Test 3: Odd Bad Laver tables `S_3`, `S_5`, `S_7` all fail left self-distributivity. -/
theorem refute_odd_badLaver_small :
    ¬ @IsShelf (Fin 3) (laverMagma 3) ∧
    ¬ @IsShelf (Fin 5) (laverMagma 5) ∧
    ¬ @IsShelf (Fin 7) (laverMagma 7) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hLD
    have h := congrArg Fin.val (hLD ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩)
    exact badLaver_odd_not_ld 3 (by decide) (by decide) h
  · intro hLD
    have h := congrArg Fin.val (hLD ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨0, by decide⟩)
    exact badLaver_odd_not_ld 5 (by decide) (by decide) h
  · intro hLD
    have h := congrArg Fin.val (hLD ⟨4, by decide⟩ ⟨6, by decide⟩ ⟨0, by decide⟩)
    exact badLaver_odd_not_ld 7 (by decide) (by decide) h

/-- Adversarial Test 4: Involutory quandles need NOT be medial (order-4 `nonMedialQ4Magma`). -/
theorem refute_kei_implies_medial :
    ¬ (∀ (n : Nat) [Magma (Fin n)], IsInvolutoryKei (Fin n) → IsMedial (Fin n)) := by
  intro h
  exact nonMedialQ4_isQuandle_not_medial.2.2 (@h 4 nonMedialQ4Magma nonMedialQ4_isQuandle_not_medial.2.1)

/-- Adversarial Test 5: Dropping finiteness breaks left-retraction-to-rack and
left-cancellative-spindle-to-quandle (explicit infinite `Nat` and `Int` countermodels). -/
theorem refute_infinite_finiteness_drops :
    (¬ ∀ (α : Type) (S : LeftRetractionShelf α), ∀ x y : α, S.op x (S.rop x y) = y) ∧
    (¬ ∀ (α : Type) [Magma α], IsSpindle α → IsLeftCancellative α → IsQuandle α) := by
  refine ⟨?_, ?_⟩
  · intro h
    exact infinite_left_retraction_fails_right_inv (h Nat natShiftRetraction)
  · intro h
    have ⟨hSp, hCanc, hNotQ⟩ := intDyadic_is_cancellative_spindle_not_quandle
    exact hNotQ (@h Int intDyadicMagma hSp hCanc)

/-- Adversarial Test 6: `LD` alone does NOT imply `Equation677` (`laverA2`), and `LD + Equation677`
does NOT imply `IsInvolutoryKei` (`alexanderF11`). -/
theorem refute_ld_implies_e677_and_e677_implies_kei :
    (¬ @Equation677 (Fin 4) (laverMagma 4)) ∧
    (@IsShelf (Fin 11) alexanderF11 ∧
      @Equation677 (Fin 11) alexanderF11 ∧
      ¬ @IsInvolutoryKei (Fin 11) alexanderF11) := by
  refine ⟨?_, alexanderF11_is_ld_e677_non_involutory.1,
          alexanderF11_is_ld_e677_non_involutory.2.1,
          alexanderF11_is_ld_e677_non_involutory.2.2.2⟩
  intro h677
  have h := h677 ⟨0, by decide⟩ ⟨1, by decide⟩
  exact absurd h (by decide)

/-- Adversarial Test 7: `E367` (`x ▷ x = (y ▷ y) ▷ y`) does NOT imply `E40` (`x ▷ x = y ▷ z`),
witnessing that finite 3-trivial zeropotent shelves need not be 2-trivial (constant). -/
theorem refute_e367_implies_e40 : ¬ FinImplies Eq367 Eq40 := by
  have h := CompleteAtlas.master_410x410_finite_complete ⟨367, by decide⟩ ⟨40, by decide⟩
  exact h.2 (by decide)

end

end SelfDistributive.AdversarialTests
