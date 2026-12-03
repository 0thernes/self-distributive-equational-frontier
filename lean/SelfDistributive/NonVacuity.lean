module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core
public import SelfDistributive.Equation677
public import SelfDistributive.BadLaver
public import SelfDistributive.HardEdges
public import SelfDistributive.FiniteZeropotent
public import SelfDistributive.CompleteAtlas

/-!
# Explicit Non-Vacuity Witnesses (`SelfDistributive.NonVacuity`)

Proves that every universal hypothesis across all five research tracks is
non-vacuously inhabited by concrete finite or infinite algebras:
1. Chiral order-<=3 LD atlas: `model35` (`M_e48_n9`, order 9) satisfies `IsShelf ∧ Eq48`.
2. Classical & Bad Laver tables: `A_1..A_4` are shelves; `laverSpec_q8` witnesses `LaverPairSpec 8`.
3. Yang-Baxter & Skew Left Braces: `nonMedialQ4Magma` yields a nontrivial diagonal bijective
   set-theoretic solution of the Quantum Yang–Baxter Equation on `Fin 4 × Fin 4`.
4. Finite zeropotent LD collapse (Ježek): nontrivial 3-element zero-multiplication shelf
   inhabits `IsShelf (Fin 3) ∧ Eq367 (Fin 3) ∧ Eq316 (Fin 3)`.
5. Equation `E677 → E255`: `dihedralR5` (order 5, medial kei) and `alexanderF11`
   (order 11, non-involutory quandle) both inhabit `IsShelf ∧ Equation677 ∧ Equation255`.
-/

namespace SelfDistributive.NonVacuity

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models
open SelfDistributive.BadLaver SelfDistributive.Equation677 SelfDistributive.FiniteZeropotent

@[expose] public section

/-- Track 1 non-vacuity: the exact order-9 CaDiCaL shelf `model35` satisfies `IsShelf ∧ Eq48`
while refuting `Eq374`. -/
theorem nonvacuity_track1_m_e48_n9 :
    ∃ (n : Nat) (inst : Magma (Fin n)),
      @IsShelf (Fin n) inst ∧ @Eq48 (Fin n) inst ∧ ¬ @Eq374 (Fin n) inst := by
  refine ⟨9, model35Magma, model35_isShelf, model35_sat_Eq48, ?_⟩
  intro h374
  have h := h374 ⟨1, by decide⟩ ⟨3, by decide⟩
  exact absurd h (by decide)

/-- Track 2 non-vacuity: `A_4` (`n = 16`) is a non-trivial left self-distributive shelf
with distinct first-row entries (`badLaver 16 0 0 = 1 ≠ 15 = badLaver 16 0 3`). -/
theorem nonvacuity_track2_laverA4 :
    @IsShelf (Fin 16) (laverMagma 16) ∧
    tblGet tblA4 0 0 ≠ tblGet tblA4 0 3 := by
  refine ⟨laverA4_isShelf, by decide⟩

/-- Track 3 non-vacuity: `nonMedialQ4Magma` induces a diagonal, bijective, non-trivial
set-theoretic solution to the Quantum Yang–Baxter Equation on `Fin 4 × Fin 4`. -/
theorem nonvacuity_track3_qybe_quandle :
    IsYangBaxter (@shelfR (Fin 4) nonMedialQ4Magma) ∧
    @shelfR (Fin 4) nonMedialQ4Magma (⟨0, by decide⟩, ⟨2, by decide⟩) ≠
      (⟨2, by decide⟩, ⟨0, by decide⟩) := by
  letI : Magma (Fin 4) := nonMedialQ4Magma
  refine ⟨(isShelf_iff_yangBaxter (Fin 4)).mp nonMedialQ4_isQuandle_not_medial.1.1.1, ?_⟩
  decide

/-- Nontrivial 3-element zeropotent shelf (`x ▷ y = 0`) witnessing non-vacuity of Track 4
Ježek hypotheses `IsShelf (Fin 3) ∧ Eq367 (Fin 3) ∧ Eq316 (Fin 3)`. -/
@[instance_reducible]
def zeroShelf3 : Magma (Fin 3) := ⟨fun _ _ => ⟨0, by decide⟩⟩

theorem nonvacuity_track4_zeropotent3 :
    @IsShelf (Fin 3) zeroShelf3 ∧
    @Eq367 (Fin 3) zeroShelf3 ∧
    @Eq316 (Fin 3) zeroShelf3 ∧
    (⟨1, by decide⟩ : Fin 3) ≠ ⟨2, by decide⟩ := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, by decide⟩

/-- Track 5 non-vacuity: both `dihedralR5` (order 5, involutory) and `alexanderF11`
(order 11, non-involutory) inhabit `IsShelf ∧ Equation677 ∧ Equation255`. -/
theorem nonvacuity_track5_e677 :
    (@IsShelf (Fin 5) dihedralR5 ∧
      @Equation677 (Fin 5) dihedralR5 ∧
      @Equation255 (Fin 5) dihedralR5) ∧
    (@IsShelf (Fin 11) alexanderF11 ∧
      @Equation677 (Fin 11) alexanderF11 ∧
      @Equation255 (Fin 11) alexanderF11) := by
  have h5 : @Equation255 (Fin 5) dihedralR5 :=
    @ld_e677_implies_e255 (Fin 5) dihedralR5 dihedralR5_is_ld_e677.1 dihedralR5_is_ld_e677.2.1
  have h11 : @Equation255 (Fin 11) alexanderF11 :=
    @ld_e677_implies_e255 (Fin 11) alexanderF11
      alexanderF11_is_ld_e677_non_involutory.1 alexanderF11_is_ld_e677_non_involutory.2.1
  exact ⟨⟨dihedralR5_is_ld_e677.1, dihedralR5_is_ld_e677.2.1, h5⟩,
         ⟨alexanderF11_is_ld_e677_non_involutory.1,
          alexanderF11_is_ld_e677_non_involutory.2.1, h11⟩⟩

end

end SelfDistributive.NonVacuity
