module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core
public import SelfDistributive.Equation677
public import SelfDistributive.BadLaver
public import SelfDistributive.FiniteZeropotent
public import SelfDistributive.CompleteAtlas
public import SelfDistributive.NonVacuity
public import SelfDistributive.AdversarialTests

/-!
# Comparator Challenge Surface (`Challenge`)

Clean, compact (`< 120` lines, `< 8 KiB`), zero-`sorry` specification module
exporting the canonical headline propositions of the Chiral Self-Distributive
Equational Universe for Comparator & multi-kernel auditing.
-/

namespace Challenge

open SelfDistributive SelfDistributive.Equations SelfDistributive.CompleteAtlas
open SelfDistributive.BadLaver SelfDistributive.Equation677 SelfDistributive.FiniteZeropotent

@[expose] public section

/-- Track 1 Headline: Complete `410 × 410 = 168,100`-pair finite-shelf chiral LD atlas
(`69,069` TRUE, `99,031` FALSE, `0` OPEN). -/
abbrev Track1_CompleteFiniteAtlas : Prop :=
  (∀ i j : Fin 410,
    (atlasFinTable i j = true → FinImplies (EqAt i) (EqAt j)) ∧
    (atlasFinTable i j = false → ¬ FinImplies (EqAt i) (EqAt j))) ∧
  countTrueFinitePairs = 69069 ∧
  410 * 410 - countTrueFinitePairs = 99031

/-- Track 1 Order-9 Separation: `E48 ⟹_fin E374` is FALSE (exact minimum order 9). -/
abbrev Track1_E48_NotImplies_E374 : Prop :=
  ¬ FinImplies Eq48 Eq374

/-- Track 2 Headline: Odd Bad Laver refutation + universal 2-adic exact-LD tail transfer
(`f(m * 2^k) ≥ 2 / m`) + classical Laver tables `A_1..A_4`. -/
abbrev Track2_BadLaverFrontier : Prop :=
  (∀ n : Nat, n ≥ 3 → n % 2 = 1 →
    badLaver n (n - 3) (badLaver n (n - 1) 0) ≠
    badLaver n (badLaver n (n - 3) (n - 1)) (badLaver n (n - 3) 0)) ∧
  (∀ (q : Nat), LaverPairSpec q → ∀ (m : Nat), m ≥ 2 →
    ∀ x y z : Nat, x < m * q → y < m * q → z < m * q → (m - 2) * q ≤ x →
      badLaver (m * q) x (badLaver (m * q) y z) =
      badLaver (m * q) (badLaver (m * q) x y) (badLaver (m * q) x z)) ∧
  @IsShelf (Fin 2) (laverMagma 2) ∧
  @IsShelf (Fin 4) (laverMagma 4) ∧
  @IsShelf (Fin 8) (laverMagma 8) ∧
  @IsShelf (Fin 16) (laverMagma 16)

/-- Track 3 Headline: Exact QYBE biconditionals + Guarnieri–Vendramin SkewLeftBrace QYBE +
minimal order-4 non-medial involutory quandle. -/
abbrev Track3_YangBaxterAndMinimalNonMedial : Prop :=
  (∀ (α : Type) [Magma α], IsShelf α ↔ IsYangBaxter (shelfR α)) ∧
  (∀ (α : Type) [Magma α], IsRack α ↔
    IsYangBaxter (shelfR α) ∧
    (∀ p q : α × α, shelfR α p = shelfR α q → p = q) ∧
    (∀ q : α × α, ∃ p : α × α, shelfR α p = q)) ∧
  (∀ (α : Type) [Magma α], IsQuandle α ↔
    IsYangBaxter (shelfR α) ∧
    (∀ p q : α × α, shelfR α p = shelfR α q → p = q) ∧
    (∀ q : α × α, ∃ p : α × α, shelfR α p = q) ∧
    (∀ x : α, shelfR α (x, x) = (x, x))) ∧
  (∀ (A : Type) (B : SkewLeftBrace A), IsYangBaxter B.ybMap) ∧
  (@IsQuandle (Fin 4) nonMedialQ4Magma ∧
    @IsInvolutoryKei (Fin 4) nonMedialQ4Magma ∧
    ¬ @IsMedial (Fin 4) nonMedialQ4Magma)

/-- Track 4 Headline: Generalized Ježek finite zeropotent 3-triviality (`E316/E367 ⟹_fin E320`)
plus finite-vs-infinite retraction and cancellative-spindle separations. -/
abbrev Track4_FiniteInfiniteSeparation : Prop :=
  (∀ (n : Nat) [Magma (Fin n)], IsShelf (Fin n) →
    (∀ x y z : Fin n, x ▷ x = y ▷ (y ▷ z)) →
    ∀ x a b c : Fin n, x ▷ x = a ▷ (b ▷ c)) ∧
  (∀ (n : Nat) (S : LeftRetractionShelf (Fin n)), ∀ x y : Fin n, S.op x (S.rop x y) = y) ∧
  (¬ ∀ x y : Nat, natShiftRetraction.op x (natShiftRetraction.rop x y) = y) ∧
  (@IsSpindle Int intDyadicMagma ∧
    @IsLeftCancellative Int intDyadicMagma ∧
    ¬ @IsQuandle Int intDyadicMagma)

/-- Track 5 Headline: `LD + E677 ⟹ IsIdempotent ∧ E255` + unrestricted finite `E677`
left-bijectivity & structural reduction + non-vacuity quandles `R_5` and `F_11`. -/
abbrev Track5_Equation677Bridge : Prop :=
  (∀ (α : Type) [Magma α], IsShelf α → Equation677 α → IsIdempotent α ∧ Equation255 α) ∧
  (∀ (n : Nat) [Magma (Fin n)], Equation677 (Fin n) → IsLeftBijective (Fin n)) ∧
  (H_FiniteE677_RightFixed →
    ∀ (n : Nat) (M : Magma (Fin n)), @Equation677 (Fin n) M → @Equation255 (Fin n) M) ∧
  (@IsShelf (Fin 5) dihedralR5 ∧ @Equation677 (Fin 5) dihedralR5) ∧
  (@IsShelf (Fin 11) alexanderF11 ∧ @Equation677 (Fin 11) alexanderF11)

end

end Challenge
