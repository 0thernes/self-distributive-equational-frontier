module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations

/-!
# Minimal Irreducible Basis of 36 Finite Shelf Countermodels (`SelfDistributive.Models`)

All `36` strictly irreducible finite shelves (orders `2` through `9`, including
the CaDiCaL-discovered exact minimum-order-9 countermodel `model35` separating
`E48` from `E374`) needed to refute all `99,031` false pairs in the `410 × 410`
chiral order-<=3 LD equational atlas. Every shelf law and satisfaction witness
is verified directly by the Lean kernel with zero `native_decide`.
-/

namespace SelfDistributive.Models

open SelfDistributive SelfDistributive.Equations

@[expose] public section

/-- Decidable finite-table left self-distributivity check on `Fin n`. -/
def checkShelfAux (n : Nat) (op : Fin n → Fin n → Fin n) : Bool :=
  (List.finRange n).all fun x =>
    (List.finRange n).all fun y =>
      (List.finRange n).all fun z =>
        decide (op x (op y z) = op (op x y) (op x z))

/-- Soundness of `checkShelfAux` (0 axioms). -/
theorem checkShelfAux_sound {n : Nat} (op : Fin n → Fin n → Fin n)
    (h : checkShelfAux n op = true) :
    @IsShelf (Fin n) ⟨op⟩ := by
  intro x y z
  have h1 := List.all_eq_true.mp h x (List.mem_finRange x)
  have h2 := List.all_eq_true.mp h1 y (List.mem_finRange y)
  have h3 := List.all_eq_true.mp h2 z (List.mem_finRange z)
  exact of_decide_eq_true h3

def checkAll1 (n : Nat) (P : Fin n → Prop) [∀ x0, Decidable (P x0)] : Bool :=
  ((List.finRange n).all fun x0 => decide (P x0))
theorem checkAll1_sound {n : Nat} (P : Fin n → Prop) [∀ x0, Decidable (P x0)]
    (h : checkAll1 n P = true) : ∀ x0, P x0 := by
  intro x0
  have h1 := List.all_eq_true.mp h x0 (List.mem_finRange x0)
  exact of_decide_eq_true h1

def checkAll2 (n : Nat) (P : Fin n → Fin n → Prop) [∀ x0 x1, Decidable (P x0 x1)] : Bool :=
  ((List.finRange n).all fun x0 => ((List.finRange n).all fun x1 => decide (P x0 x1)))
theorem checkAll2_sound {n : Nat} (P : Fin n → Fin n → Prop) [∀ x0 x1, Decidable (P x0 x1)]
    (h : checkAll2 n P = true) : ∀ x0 x1, P x0 x1 := by
  intro x0 x1
  have h1 := List.all_eq_true.mp h x0 (List.mem_finRange x0)
  have h2 := List.all_eq_true.mp h1 x1 (List.mem_finRange x1)
  exact of_decide_eq_true h2

def checkAll3 (n : Nat) (P : Fin n → Fin n → Fin n → Prop) [∀ x0 x1 x2, Decidable (P x0 x1 x2)] : Bool :=
  ((List.finRange n).all fun x0 => ((List.finRange n).all fun x1 => ((List.finRange n).all fun x2 => decide (P x0 x1 x2))))
theorem checkAll3_sound {n : Nat} (P : Fin n → Fin n → Fin n → Prop) [∀ x0 x1 x2, Decidable (P x0 x1 x2)]
    (h : checkAll3 n P = true) : ∀ x0 x1 x2, P x0 x1 x2 := by
  intro x0 x1 x2
  have h1 := List.all_eq_true.mp h x0 (List.mem_finRange x0)
  have h2 := List.all_eq_true.mp h1 x1 (List.mem_finRange x1)
  have h3 := List.all_eq_true.mp h2 x2 (List.mem_finRange x2)
  exact of_decide_eq_true h3

def checkAll4 (n : Nat) (P : Fin n → Fin n → Fin n → Fin n → Prop) [∀ x0 x1 x2 x3, Decidable (P x0 x1 x2 x3)] : Bool :=
  ((List.finRange n).all fun x0 => ((List.finRange n).all fun x1 => ((List.finRange n).all fun x2 => ((List.finRange n).all fun x3 => decide (P x0 x1 x2 x3)))))
theorem checkAll4_sound {n : Nat} (P : Fin n → Fin n → Fin n → Fin n → Prop) [∀ x0 x1 x2 x3, Decidable (P x0 x1 x2 x3)]
    (h : checkAll4 n P = true) : ∀ x0 x1 x2 x3, P x0 x1 x2 x3 := by
  intro x0 x1 x2 x3
  have h1 := List.all_eq_true.mp h x0 (List.mem_finRange x0)
  have h2 := List.all_eq_true.mp h1 x1 (List.mem_finRange x1)
  have h3 := List.all_eq_true.mp h2 x2 (List.mem_finRange x2)
  have h4 := List.all_eq_true.mp h3 x3 (List.mem_finRange x3)
  exact of_decide_eq_true h4

def checkAll5 (n : Nat) (P : Fin n → Fin n → Fin n → Fin n → Fin n → Prop) [∀ x0 x1 x2 x3 x4, Decidable (P x0 x1 x2 x3 x4)] : Bool :=
  ((List.finRange n).all fun x0 => ((List.finRange n).all fun x1 => ((List.finRange n).all fun x2 => ((List.finRange n).all fun x3 => ((List.finRange n).all fun x4 => decide (P x0 x1 x2 x3 x4))))))
theorem checkAll5_sound {n : Nat} (P : Fin n → Fin n → Fin n → Fin n → Fin n → Prop) [∀ x0 x1 x2 x3 x4, Decidable (P x0 x1 x2 x3 x4)]
    (h : checkAll5 n P = true) : ∀ x0 x1 x2 x3 x4, P x0 x1 x2 x3 x4 := by
  intro x0 x1 x2 x3 x4
  have h1 := List.all_eq_true.mp h x0 (List.mem_finRange x0)
  have h2 := List.all_eq_true.mp h1 x1 (List.mem_finRange x1)
  have h3 := List.all_eq_true.mp h2 x2 (List.mem_finRange x2)
  have h4 := List.all_eq_true.mp h3 x3 (List.mem_finRange x3)
  have h5 := List.all_eq_true.mp h4 x4 (List.mem_finRange x4)
  exact of_decide_eq_true h5

/-- Irreducible shelf model `M0` (`exact_n2_0`, order `2`). -/
def model0Op (x y : Fin 2) : Fin 2 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model0Magma : Magma (Fin 2) := ⟨model0Op⟩

theorem model0_isShelf : @IsShelf (Fin 2) model0Magma :=
  checkShelfAux_sound model0Op (by decide)

/-- Irreducible shelf model `M1` (`exact_n2_1`, order `2`). -/
def model1Op (x y : Fin 2) : Fin 2 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model1Magma : Magma (Fin 2) := ⟨model1Op⟩

theorem model1_isShelf : @IsShelf (Fin 2) model1Magma :=
  checkShelfAux_sound model1Op (by decide)

/-- Irreducible shelf model `M2` (`exact_n2_2`, order `2`). -/
def model2Op (x y : Fin 2) : Fin 2 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model2Magma : Magma (Fin 2) := ⟨model2Op⟩

theorem model2_isShelf : @IsShelf (Fin 2) model2Magma :=
  checkShelfAux_sound model2Op (by decide)

/-- Irreducible shelf model `M3` (`exact_n2_3`, order `2`). -/
def model3Op (x y : Fin 2) : Fin 2 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨1, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model3Magma : Magma (Fin 2) := ⟨model3Op⟩

theorem model3_isShelf : @IsShelf (Fin 2) model3Magma :=
  checkShelfAux_sound model3Op (by decide)

/-- Irreducible shelf model `M4` (`exact_n2_4`, order `2`). -/
def model4Op (x y : Fin 2) : Fin 2 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨1, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model4Magma : Magma (Fin 2) := ⟨model4Op⟩

theorem model4_isShelf : @IsShelf (Fin 2) model4Magma :=
  checkShelfAux_sound model4Op (by decide)

/-- Irreducible shelf model `M5` (`exact_n2_6`, order `2`). -/
def model5Op (x y : Fin 2) : Fin 2 :=
  match x.val, y.val with
  | 0, 0 => ⟨1, by decide⟩ | 0, 1 => ⟨0, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model5Magma : Magma (Fin 2) := ⟨model5Op⟩

theorem model5_isShelf : @IsShelf (Fin 2) model5Magma :=
  checkShelfAux_sound model5Op (by decide)

/-- Irreducible shelf model `M6` (`exact_n3_1`, order `3`). -/
def model6Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩ | 0, 2 => ⟨0, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨0, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model6Magma : Magma (Fin 3) := ⟨model6Op⟩

theorem model6_isShelf : @IsShelf (Fin 3) model6Magma :=
  checkShelfAux_sound model6Op (by decide)

/-- Irreducible shelf model `M7` (`exact_n3_129`, order `3`). -/
def model7Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨1, by decide⟩
  | 1, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model7Magma : Magma (Fin 3) := ⟨model7Op⟩

theorem model7_isShelf : @IsShelf (Fin 3) model7Magma :=
  checkShelfAux_sound model7Op (by decide)

/-- Irreducible shelf model `M8` (`exact_n3_175`, order `3`). -/
def model8Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨1, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨0, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨2, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model8Magma : Magma (Fin 3) := ⟨model8Op⟩

theorem model8_isShelf : @IsShelf (Fin 3) model8Magma :=
  checkShelfAux_sound model8Op (by decide)

/-- Irreducible shelf model `M9` (`exact_n3_25`, order `3`). -/
def model9Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩ | 0, 2 => ⟨0, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 2, 0 => ⟨2, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model9Magma : Magma (Fin 3) := ⟨model9Op⟩

theorem model9_isShelf : @IsShelf (Fin 3) model9Magma :=
  checkShelfAux_sound model9Op (by decide)

/-- Irreducible shelf model `M10` (`exact_n3_36`, order `3`). -/
def model10Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩ | 0, 2 => ⟨0, by decide⟩
  | 1, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨1, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model10Magma : Magma (Fin 3) := ⟨model10Op⟩

theorem model10_isShelf : @IsShelf (Fin 3) model10Magma :=
  checkShelfAux_sound model10Op (by decide)

/-- Irreducible shelf model `M11` (`exact_n3_4`, order `3`). -/
def model11Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩ | 0, 2 => ⟨0, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨0, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model11Magma : Magma (Fin 3) := ⟨model11Op⟩

theorem model11_isShelf : @IsShelf (Fin 3) model11Magma :=
  checkShelfAux_sound model11Op (by decide)

/-- Irreducible shelf model `M12` (`exact_n3_41`, order `3`). -/
def model12Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩ | 0, 2 => ⟨1, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨0, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨0, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model12Magma : Magma (Fin 3) := ⟨model12Op⟩

theorem model12_isShelf : @IsShelf (Fin 3) model12Magma :=
  checkShelfAux_sound model12Op (by decide)

/-- Irreducible shelf model `M13` (`exact_n3_55`, order `3`). -/
def model13Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨0, by decide⟩ | 0, 2 => ⟨2, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨2, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨1, by decide⟩ | 2, 2 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model13Magma : Magma (Fin 3) := ⟨model13Op⟩

theorem model13_isShelf : @IsShelf (Fin 3) model13Magma :=
  checkShelfAux_sound model13Op (by decide)

/-- Irreducible shelf model `M14` (`exact_n3_77`, order `3`). -/
def model14Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨1, by decide⟩ | 0, 2 => ⟨2, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨0, by decide⟩ | 1, 2 => ⟨0, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨1, by decide⟩ | 2, 2 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model14Magma : Magma (Fin 3) := ⟨model14Op⟩

theorem model14_isShelf : @IsShelf (Fin 3) model14Magma :=
  checkShelfAux_sound model14Op (by decide)

/-- Irreducible shelf model `M15` (`exact_n3_95`, order `3`). -/
def model15Op (x y : Fin 3) : Fin 3 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨1, by decide⟩ | 0, 2 => ⟨2, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨2, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model15Magma : Magma (Fin 3) := ⟨model15Op⟩

theorem model15_isShelf : @IsShelf (Fin 3) model15Magma :=
  checkShelfAux_sound model15Op (by decide)

/-- Irreducible shelf model `M16` (`laver_A2`, order `4`). -/
def model16Op (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨1, by decide⟩ | 0, 1 => ⟨3, by decide⟩ | 0, 2 => ⟨1, by decide⟩ | 0, 3 => ⟨3, by decide⟩
  | 1, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨3, by decide⟩ | 1, 2 => ⟨2, by decide⟩ | 1, 3 => ⟨3, by decide⟩
  | 2, 0 => ⟨3, by decide⟩ | 2, 1 => ⟨3, by decide⟩ | 2, 2 => ⟨3, by decide⟩ | 2, 3 => ⟨3, by decide⟩
  | 3, 0 => ⟨0, by decide⟩ | 3, 1 => ⟨1, by decide⟩ | 3, 2 => ⟨2, by decide⟩ | 3, 3 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model16Magma : Magma (Fin 4) := ⟨model16Op⟩

theorem model16_isShelf : @IsShelf (Fin 4) model16Magma :=
  checkShelfAux_sound model16Op (by decide)

/-- Irreducible shelf model `M17` (`sat_n4_E237_not_E394`, order `4`). -/
def model17Op (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨3, by decide⟩ | 0, 2 => ⟨2, by decide⟩ | 0, 3 => ⟨3, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨2, by decide⟩ | 1, 3 => ⟨3, by decide⟩
  | 2, 0 => ⟨3, by decide⟩ | 2, 1 => ⟨3, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨3, by decide⟩
  | 3, 0 => ⟨0, by decide⟩ | 3, 1 => ⟨1, by decide⟩ | 3, 2 => ⟨2, by decide⟩ | 3, 3 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model17Magma : Magma (Fin 4) := ⟨model17Op⟩

theorem model17_isShelf : @IsShelf (Fin 4) model17Magma :=
  checkShelfAux_sound model17Op (by decide)

/-- Irreducible shelf model `M18` (`sat_n4_E362_not_E37`, order `4`). -/
def model18Op (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨3, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨3, by decide⟩ | 0, 3 => ⟨3, by decide⟩
  | 1, 0 => ⟨3, by decide⟩ | 1, 1 => ⟨3, by decide⟩ | 1, 2 => ⟨3, by decide⟩ | 1, 3 => ⟨3, by decide⟩
  | 2, 0 => ⟨3, by decide⟩ | 2, 1 => ⟨3, by decide⟩ | 2, 2 => ⟨3, by decide⟩ | 2, 3 => ⟨3, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨3, by decide⟩ | 3, 2 => ⟨3, by decide⟩ | 3, 3 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model18Magma : Magma (Fin 4) := ⟨model18Op⟩

theorem model18_isShelf : @IsShelf (Fin 4) model18Magma :=
  checkShelfAux_sound model18Op (by decide)

/-- Irreducible shelf model `M19` (`sat_n4_E378_not_E37`, order `4`). -/
def model19Op (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨3, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨3, by decide⟩ | 0, 3 => ⟨3, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨1, by decide⟩ | 1, 3 => ⟨1, by decide⟩
  | 2, 0 => ⟨2, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨2, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨3, by decide⟩ | 3, 2 => ⟨3, by decide⟩ | 3, 3 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model19Magma : Magma (Fin 4) := ⟨model19Op⟩

theorem model19_isShelf : @IsShelf (Fin 4) model19Magma :=
  checkShelfAux_sound model19Op (by decide)

/-- Irreducible shelf model `M20` (`sat_n4_E47_not_E101`, order `4`). -/
def model20Op (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨3, by decide⟩ | 0, 3 => ⟨0, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨1, by decide⟩ | 1, 3 => ⟨1, by decide⟩
  | 2, 0 => ⟨2, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨2, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨2, by decide⟩ | 3, 2 => ⟨3, by decide⟩ | 3, 3 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model20Magma : Magma (Fin 4) := ⟨model20Op⟩

theorem model20_isShelf : @IsShelf (Fin 4) model20Magma :=
  checkShelfAux_sound model20Op (by decide)

/-- Irreducible shelf model `M21` (`tetra_Q4`, order `4`). -/
def model21Op (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨3, by decide⟩ | 0, 3 => ⟨1, by decide⟩
  | 1, 0 => ⟨3, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨0, by decide⟩ | 1, 3 => ⟨2, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨3, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨0, by decide⟩
  | 3, 0 => ⟨2, by decide⟩ | 3, 1 => ⟨0, by decide⟩ | 3, 2 => ⟨1, by decide⟩ | 3, 3 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model21Magma : Magma (Fin 4) := ⟨model21Op⟩

theorem model21_isShelf : @IsShelf (Fin 4) model21Magma :=
  checkShelfAux_sound model21Op (by decide)

/-- Irreducible shelf model `M22` (`aff_m5_a2_b4_c0`, order `5`). -/
def model22Op (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨4, by decide⟩ | 0, 3 => ⟨1, by decide⟩ | 0, 4 => ⟨3, by decide⟩
  | 1, 0 => ⟨4, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨3, by decide⟩ | 1, 3 => ⟨0, by decide⟩ | 1, 4 => ⟨2, by decide⟩
  | 2, 0 => ⟨3, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨4, by decide⟩ | 2, 4 => ⟨1, by decide⟩
  | 3, 0 => ⟨2, by decide⟩ | 3, 1 => ⟨4, by decide⟩ | 3, 2 => ⟨1, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨0, by decide⟩
  | 4, 0 => ⟨1, by decide⟩ | 4, 1 => ⟨3, by decide⟩ | 4, 2 => ⟨0, by decide⟩ | 4, 3 => ⟨2, by decide⟩ | 4, 4 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model22Magma : Magma (Fin 5) := ⟨model22Op⟩

theorem model22_isShelf : @IsShelf (Fin 5) model22Magma :=
  checkShelfAux_sound model22Op (by decide)

/-- Irreducible shelf model `M23` (`aff_m5_a3_b3_c0`, order `5`). -/
def model23Op (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨3, by decide⟩ | 0, 2 => ⟨1, by decide⟩ | 0, 3 => ⟨4, by decide⟩ | 0, 4 => ⟨2, by decide⟩
  | 1, 0 => ⟨3, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨4, by decide⟩ | 1, 3 => ⟨2, by decide⟩ | 1, 4 => ⟨0, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨4, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨0, by decide⟩ | 2, 4 => ⟨3, by decide⟩
  | 3, 0 => ⟨4, by decide⟩ | 3, 1 => ⟨2, by decide⟩ | 3, 2 => ⟨0, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨1, by decide⟩
  | 4, 0 => ⟨2, by decide⟩ | 4, 1 => ⟨0, by decide⟩ | 4, 2 => ⟨3, by decide⟩ | 4, 3 => ⟨1, by decide⟩ | 4, 4 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model23Magma : Magma (Fin 5) := ⟨model23Op⟩

theorem model23_isShelf : @IsShelf (Fin 5) model23Magma :=
  checkShelfAux_sound model23Op (by decide)

/-- Irreducible shelf model `M24` (`aff_m5_a4_b2_c0`, order `5`). -/
def model24Op (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨4, by decide⟩ | 0, 2 => ⟨3, by decide⟩ | 0, 3 => ⟨2, by decide⟩ | 0, 4 => ⟨1, by decide⟩
  | 1, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨0, by decide⟩ | 1, 3 => ⟨4, by decide⟩ | 1, 4 => ⟨3, by decide⟩
  | 2, 0 => ⟨4, by decide⟩ | 2, 1 => ⟨3, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨1, by decide⟩ | 2, 4 => ⟨0, by decide⟩
  | 3, 0 => ⟨1, by decide⟩ | 3, 1 => ⟨0, by decide⟩ | 3, 2 => ⟨4, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨2, by decide⟩
  | 4, 0 => ⟨3, by decide⟩ | 4, 1 => ⟨2, by decide⟩ | 4, 2 => ⟨1, by decide⟩ | 4, 3 => ⟨0, by decide⟩ | 4, 4 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model24Magma : Magma (Fin 5) := ⟨model24Op⟩

theorem model24_isShelf : @IsShelf (Fin 5) model24Magma :=
  checkShelfAux_sound model24Op (by decide)

/-- Irreducible shelf model `M25` (`sat_n5_E103_not_E374`, order `5`). -/
def model25Op (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨3, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨2, by decide⟩ | 0, 3 => ⟨0, by decide⟩ | 0, 4 => ⟨2, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨2, by decide⟩ | 1, 3 => ⟨3, by decide⟩ | 1, 4 => ⟨4, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨1, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨3, by decide⟩ | 2, 4 => ⟨4, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨4, by decide⟩ | 3, 2 => ⟨2, by decide⟩ | 3, 3 => ⟨0, by decide⟩ | 3, 4 => ⟨2, by decide⟩
  | 4, 0 => ⟨0, by decide⟩ | 4, 1 => ⟨1, by decide⟩ | 4, 2 => ⟨2, by decide⟩ | 4, 3 => ⟨3, by decide⟩ | 4, 4 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model25Magma : Magma (Fin 5) := ⟨model25Op⟩

theorem model25_isShelf : @IsShelf (Fin 5) model25Magma :=
  checkShelfAux_sound model25Op (by decide)

/-- Irreducible shelf model `M26` (`sat_n5_E230_not_E210`, order `5`). -/
def model26Op (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨2, by decide⟩ | 0, 1 => ⟨1, by decide⟩ | 0, 2 => ⟨2, by decide⟩ | 0, 3 => ⟨3, by decide⟩ | 0, 4 => ⟨4, by decide⟩
  | 1, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨4, by decide⟩ | 1, 2 => ⟨2, by decide⟩ | 1, 3 => ⟨4, by decide⟩ | 1, 4 => ⟨2, by decide⟩
  | 2, 0 => ⟨0, by decide⟩ | 2, 1 => ⟨1, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨3, by decide⟩ | 2, 4 => ⟨4, by decide⟩
  | 3, 0 => ⟨2, by decide⟩ | 3, 1 => ⟨2, by decide⟩ | 3, 2 => ⟨2, by decide⟩ | 3, 3 => ⟨2, by decide⟩ | 3, 4 => ⟨2, by decide⟩
  | 4, 0 => ⟨2, by decide⟩ | 4, 1 => ⟨3, by decide⟩ | 4, 2 => ⟨2, by decide⟩ | 4, 3 => ⟨3, by decide⟩ | 4, 4 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model26Magma : Magma (Fin 5) := ⟨model26Op⟩

theorem model26_isShelf : @IsShelf (Fin 5) model26Magma :=
  checkShelfAux_sound model26Op (by decide)

/-- Irreducible shelf model `M27` (`sat_n5_E27_not_E237`, order `5`). -/
def model27Op (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨1, by decide⟩ | 0, 2 => ⟨2, by decide⟩ | 0, 3 => ⟨3, by decide⟩ | 0, 4 => ⟨4, by decide⟩
  | 1, 0 => ⟨3, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨2, by decide⟩ | 1, 3 => ⟨2, by decide⟩ | 1, 4 => ⟨3, by decide⟩
  | 2, 0 => ⟨4, by decide⟩ | 2, 1 => ⟨1, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨3, by decide⟩ | 2, 4 => ⟨4, by decide⟩
  | 3, 0 => ⟨0, by decide⟩ | 3, 1 => ⟨1, by decide⟩ | 3, 2 => ⟨2, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨4, by decide⟩
  | 4, 0 => ⟨0, by decide⟩ | 4, 1 => ⟨1, by decide⟩ | 4, 2 => ⟨2, by decide⟩ | 4, 3 => ⟨3, by decide⟩ | 4, 4 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model27Magma : Magma (Fin 5) := ⟨model27Op⟩

theorem model27_isShelf : @IsShelf (Fin 5) model27Magma :=
  checkShelfAux_sound model27Op (by decide)

/-- Irreducible shelf model `M28` (`sat_n5_E371_not_E365`, order `5`). -/
def model28Op (x y : Fin 5) : Fin 5 :=
  match x.val, y.val with
  | 0, 0 => ⟨4, by decide⟩ | 0, 1 => ⟨4, by decide⟩ | 0, 2 => ⟨1, by decide⟩ | 0, 3 => ⟨4, by decide⟩ | 0, 4 => ⟨4, by decide⟩
  | 1, 0 => ⟨3, by decide⟩ | 1, 1 => ⟨4, by decide⟩ | 1, 2 => ⟨4, by decide⟩ | 1, 3 => ⟨4, by decide⟩ | 1, 4 => ⟨4, by decide⟩
  | 2, 0 => ⟨3, by decide⟩ | 2, 1 => ⟨4, by decide⟩ | 2, 2 => ⟨4, by decide⟩ | 2, 3 => ⟨4, by decide⟩ | 2, 4 => ⟨4, by decide⟩
  | 3, 0 => ⟨4, by decide⟩ | 3, 1 => ⟨4, by decide⟩ | 3, 2 => ⟨1, by decide⟩ | 3, 3 => ⟨4, by decide⟩ | 3, 4 => ⟨4, by decide⟩
  | 4, 0 => ⟨4, by decide⟩ | 4, 1 => ⟨4, by decide⟩ | 4, 2 => ⟨4, by decide⟩ | 4, 3 => ⟨4, by decide⟩ | 4, 4 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model28Magma : Magma (Fin 5) := ⟨model28Op⟩

theorem model28_isShelf : @IsShelf (Fin 5) model28Magma :=
  checkShelfAux_sound model28Op (by decide)

/-- Irreducible shelf model `M29` (`sat_n6_E100_not_E374`, order `6`). -/
def model29Op (x y : Fin 6) : Fin 6 :=
  match x.val, y.val with
  | 0, 0 => ⟨3, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨0, by decide⟩ | 0, 3 => ⟨0, by decide⟩ | 0, 4 => ⟨5, by decide⟩ | 0, 5 => ⟨3, by decide⟩
  | 1, 0 => ⟨4, by decide⟩ | 1, 1 => ⟨4, by decide⟩ | 1, 2 => ⟨1, by decide⟩ | 1, 3 => ⟨1, by decide⟩ | 1, 4 => ⟨1, by decide⟩ | 1, 5 => ⟨4, by decide⟩
  | 2, 0 => ⟨2, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨5, by decide⟩ | 2, 3 => ⟨5, by decide⟩ | 2, 4 => ⟨5, by decide⟩ | 2, 5 => ⟨2, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨3, by decide⟩ | 3, 2 => ⟨0, by decide⟩ | 3, 3 => ⟨0, by decide⟩ | 3, 4 => ⟨0, by decide⟩ | 3, 5 => ⟨3, by decide⟩
  | 4, 0 => ⟨4, by decide⟩ | 4, 1 => ⟨4, by decide⟩ | 4, 2 => ⟨1, by decide⟩ | 4, 3 => ⟨1, by decide⟩ | 4, 4 => ⟨1, by decide⟩ | 4, 5 => ⟨4, by decide⟩
  | 5, 0 => ⟨2, by decide⟩ | 5, 1 => ⟨2, by decide⟩ | 5, 2 => ⟨5, by decide⟩ | 5, 3 => ⟨5, by decide⟩ | 5, 4 => ⟨5, by decide⟩ | 5, 5 => ⟨2, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model29Magma : Magma (Fin 6) := ⟨model29Op⟩

theorem model29_isShelf : @IsShelf (Fin 6) model29Magma :=
  checkShelfAux_sound model29Op (by decide)

/-- Irreducible shelf model `M30` (`aff_m7_a2_b6_c0`, order `7`). -/
def model30Op (x y : Fin 7) : Fin 7 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨4, by decide⟩ | 0, 3 => ⟨6, by decide⟩ | 0, 4 => ⟨1, by decide⟩ | 0, 5 => ⟨3, by decide⟩ | 0, 6 => ⟨5, by decide⟩
  | 1, 0 => ⟨6, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨3, by decide⟩ | 1, 3 => ⟨5, by decide⟩ | 1, 4 => ⟨0, by decide⟩ | 1, 5 => ⟨2, by decide⟩ | 1, 6 => ⟨4, by decide⟩
  | 2, 0 => ⟨5, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨4, by decide⟩ | 2, 4 => ⟨6, by decide⟩ | 2, 5 => ⟨1, by decide⟩ | 2, 6 => ⟨3, by decide⟩
  | 3, 0 => ⟨4, by decide⟩ | 3, 1 => ⟨6, by decide⟩ | 3, 2 => ⟨1, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨5, by decide⟩ | 3, 5 => ⟨0, by decide⟩ | 3, 6 => ⟨2, by decide⟩
  | 4, 0 => ⟨3, by decide⟩ | 4, 1 => ⟨5, by decide⟩ | 4, 2 => ⟨0, by decide⟩ | 4, 3 => ⟨2, by decide⟩ | 4, 4 => ⟨4, by decide⟩ | 4, 5 => ⟨6, by decide⟩ | 4, 6 => ⟨1, by decide⟩
  | 5, 0 => ⟨2, by decide⟩ | 5, 1 => ⟨4, by decide⟩ | 5, 2 => ⟨6, by decide⟩ | 5, 3 => ⟨1, by decide⟩ | 5, 4 => ⟨3, by decide⟩ | 5, 5 => ⟨5, by decide⟩ | 5, 6 => ⟨0, by decide⟩
  | 6, 0 => ⟨1, by decide⟩ | 6, 1 => ⟨3, by decide⟩ | 6, 2 => ⟨5, by decide⟩ | 6, 3 => ⟨0, by decide⟩ | 6, 4 => ⟨2, by decide⟩ | 6, 5 => ⟨4, by decide⟩ | 6, 6 => ⟨6, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model30Magma : Magma (Fin 7) := ⟨model30Op⟩

theorem model30_isShelf : @IsShelf (Fin 7) model30Magma :=
  checkShelfAux_sound model30Op (by decide)

/-- Irreducible shelf model `M31` (`aff_m7_a4_b4_c0`, order `7`). -/
def model31Op (x y : Fin 7) : Fin 7 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨4, by decide⟩ | 0, 2 => ⟨1, by decide⟩ | 0, 3 => ⟨5, by decide⟩ | 0, 4 => ⟨2, by decide⟩ | 0, 5 => ⟨6, by decide⟩ | 0, 6 => ⟨3, by decide⟩
  | 1, 0 => ⟨4, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨5, by decide⟩ | 1, 3 => ⟨2, by decide⟩ | 1, 4 => ⟨6, by decide⟩ | 1, 5 => ⟨3, by decide⟩ | 1, 6 => ⟨0, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨5, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨6, by decide⟩ | 2, 4 => ⟨3, by decide⟩ | 2, 5 => ⟨0, by decide⟩ | 2, 6 => ⟨4, by decide⟩
  | 3, 0 => ⟨5, by decide⟩ | 3, 1 => ⟨2, by decide⟩ | 3, 2 => ⟨6, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨0, by decide⟩ | 3, 5 => ⟨4, by decide⟩ | 3, 6 => ⟨1, by decide⟩
  | 4, 0 => ⟨2, by decide⟩ | 4, 1 => ⟨6, by decide⟩ | 4, 2 => ⟨3, by decide⟩ | 4, 3 => ⟨0, by decide⟩ | 4, 4 => ⟨4, by decide⟩ | 4, 5 => ⟨1, by decide⟩ | 4, 6 => ⟨5, by decide⟩
  | 5, 0 => ⟨6, by decide⟩ | 5, 1 => ⟨3, by decide⟩ | 5, 2 => ⟨0, by decide⟩ | 5, 3 => ⟨4, by decide⟩ | 5, 4 => ⟨1, by decide⟩ | 5, 5 => ⟨5, by decide⟩ | 5, 6 => ⟨2, by decide⟩
  | 6, 0 => ⟨3, by decide⟩ | 6, 1 => ⟨0, by decide⟩ | 6, 2 => ⟨4, by decide⟩ | 6, 3 => ⟨1, by decide⟩ | 6, 4 => ⟨5, by decide⟩ | 6, 5 => ⟨2, by decide⟩ | 6, 6 => ⟨6, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model31Magma : Magma (Fin 7) := ⟨model31Op⟩

theorem model31_isShelf : @IsShelf (Fin 7) model31Magma :=
  checkShelfAux_sound model31Op (by decide)

/-- Irreducible shelf model `M32` (`aff_m7_a6_b2_c0`, order `7`). -/
def model32Op (x y : Fin 7) : Fin 7 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨6, by decide⟩ | 0, 2 => ⟨5, by decide⟩ | 0, 3 => ⟨4, by decide⟩ | 0, 4 => ⟨3, by decide⟩ | 0, 5 => ⟨2, by decide⟩ | 0, 6 => ⟨1, by decide⟩
  | 1, 0 => ⟨2, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨0, by decide⟩ | 1, 3 => ⟨6, by decide⟩ | 1, 4 => ⟨5, by decide⟩ | 1, 5 => ⟨4, by decide⟩ | 1, 6 => ⟨3, by decide⟩
  | 2, 0 => ⟨4, by decide⟩ | 2, 1 => ⟨3, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨1, by decide⟩ | 2, 4 => ⟨0, by decide⟩ | 2, 5 => ⟨6, by decide⟩ | 2, 6 => ⟨5, by decide⟩
  | 3, 0 => ⟨6, by decide⟩ | 3, 1 => ⟨5, by decide⟩ | 3, 2 => ⟨4, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨2, by decide⟩ | 3, 5 => ⟨1, by decide⟩ | 3, 6 => ⟨0, by decide⟩
  | 4, 0 => ⟨1, by decide⟩ | 4, 1 => ⟨0, by decide⟩ | 4, 2 => ⟨6, by decide⟩ | 4, 3 => ⟨5, by decide⟩ | 4, 4 => ⟨4, by decide⟩ | 4, 5 => ⟨3, by decide⟩ | 4, 6 => ⟨2, by decide⟩
  | 5, 0 => ⟨3, by decide⟩ | 5, 1 => ⟨2, by decide⟩ | 5, 2 => ⟨1, by decide⟩ | 5, 3 => ⟨0, by decide⟩ | 5, 4 => ⟨6, by decide⟩ | 5, 5 => ⟨5, by decide⟩ | 5, 6 => ⟨4, by decide⟩
  | 6, 0 => ⟨5, by decide⟩ | 6, 1 => ⟨4, by decide⟩ | 6, 2 => ⟨3, by decide⟩ | 6, 3 => ⟨2, by decide⟩ | 6, 4 => ⟨1, by decide⟩ | 6, 5 => ⟨0, by decide⟩ | 6, 6 => ⟨6, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model32Magma : Magma (Fin 7) := ⟨model32Op⟩

theorem model32_isShelf : @IsShelf (Fin 7) model32Magma :=
  checkShelfAux_sound model32Op (by decide)

/-- Irreducible shelf model `M33` (`aff_m8_a2_b7_c0`, order `8`). -/
def model33Op (x y : Fin 8) : Fin 8 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨4, by decide⟩ | 0, 3 => ⟨6, by decide⟩ | 0, 4 => ⟨0, by decide⟩ | 0, 5 => ⟨2, by decide⟩ | 0, 6 => ⟨4, by decide⟩ | 0, 7 => ⟨6, by decide⟩
  | 1, 0 => ⟨7, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨3, by decide⟩ | 1, 3 => ⟨5, by decide⟩ | 1, 4 => ⟨7, by decide⟩ | 1, 5 => ⟨1, by decide⟩ | 1, 6 => ⟨3, by decide⟩ | 1, 7 => ⟨5, by decide⟩
  | 2, 0 => ⟨6, by decide⟩ | 2, 1 => ⟨0, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨4, by decide⟩ | 2, 4 => ⟨6, by decide⟩ | 2, 5 => ⟨0, by decide⟩ | 2, 6 => ⟨2, by decide⟩ | 2, 7 => ⟨4, by decide⟩
  | 3, 0 => ⟨5, by decide⟩ | 3, 1 => ⟨7, by decide⟩ | 3, 2 => ⟨1, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨5, by decide⟩ | 3, 5 => ⟨7, by decide⟩ | 3, 6 => ⟨1, by decide⟩ | 3, 7 => ⟨3, by decide⟩
  | 4, 0 => ⟨4, by decide⟩ | 4, 1 => ⟨6, by decide⟩ | 4, 2 => ⟨0, by decide⟩ | 4, 3 => ⟨2, by decide⟩ | 4, 4 => ⟨4, by decide⟩ | 4, 5 => ⟨6, by decide⟩ | 4, 6 => ⟨0, by decide⟩ | 4, 7 => ⟨2, by decide⟩
  | 5, 0 => ⟨3, by decide⟩ | 5, 1 => ⟨5, by decide⟩ | 5, 2 => ⟨7, by decide⟩ | 5, 3 => ⟨1, by decide⟩ | 5, 4 => ⟨3, by decide⟩ | 5, 5 => ⟨5, by decide⟩ | 5, 6 => ⟨7, by decide⟩ | 5, 7 => ⟨1, by decide⟩
  | 6, 0 => ⟨2, by decide⟩ | 6, 1 => ⟨4, by decide⟩ | 6, 2 => ⟨6, by decide⟩ | 6, 3 => ⟨0, by decide⟩ | 6, 4 => ⟨2, by decide⟩ | 6, 5 => ⟨4, by decide⟩ | 6, 6 => ⟨6, by decide⟩ | 6, 7 => ⟨0, by decide⟩
  | 7, 0 => ⟨1, by decide⟩ | 7, 1 => ⟨3, by decide⟩ | 7, 2 => ⟨5, by decide⟩ | 7, 3 => ⟨7, by decide⟩ | 7, 4 => ⟨1, by decide⟩ | 7, 5 => ⟨3, by decide⟩ | 7, 6 => ⟨5, by decide⟩ | 7, 7 => ⟨7, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model33Magma : Magma (Fin 8) := ⟨model33Op⟩

theorem model33_isShelf : @IsShelf (Fin 8) model33Magma :=
  checkShelfAux_sound model33Op (by decide)

/-- Irreducible shelf model `M34` (`aff_m8_a3_b6_c0`, order `8`). -/
def model34Op (x y : Fin 8) : Fin 8 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨3, by decide⟩ | 0, 2 => ⟨6, by decide⟩ | 0, 3 => ⟨1, by decide⟩ | 0, 4 => ⟨4, by decide⟩ | 0, 5 => ⟨7, by decide⟩ | 0, 6 => ⟨2, by decide⟩ | 0, 7 => ⟨5, by decide⟩
  | 1, 0 => ⟨6, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨4, by decide⟩ | 1, 3 => ⟨7, by decide⟩ | 1, 4 => ⟨2, by decide⟩ | 1, 5 => ⟨5, by decide⟩ | 1, 6 => ⟨0, by decide⟩ | 1, 7 => ⟨3, by decide⟩
  | 2, 0 => ⟨4, by decide⟩ | 2, 1 => ⟨7, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨5, by decide⟩ | 2, 4 => ⟨0, by decide⟩ | 2, 5 => ⟨3, by decide⟩ | 2, 6 => ⟨6, by decide⟩ | 2, 7 => ⟨1, by decide⟩
  | 3, 0 => ⟨2, by decide⟩ | 3, 1 => ⟨5, by decide⟩ | 3, 2 => ⟨0, by decide⟩ | 3, 3 => ⟨3, by decide⟩ | 3, 4 => ⟨6, by decide⟩ | 3, 5 => ⟨1, by decide⟩ | 3, 6 => ⟨4, by decide⟩ | 3, 7 => ⟨7, by decide⟩
  | 4, 0 => ⟨0, by decide⟩ | 4, 1 => ⟨3, by decide⟩ | 4, 2 => ⟨6, by decide⟩ | 4, 3 => ⟨1, by decide⟩ | 4, 4 => ⟨4, by decide⟩ | 4, 5 => ⟨7, by decide⟩ | 4, 6 => ⟨2, by decide⟩ | 4, 7 => ⟨5, by decide⟩
  | 5, 0 => ⟨6, by decide⟩ | 5, 1 => ⟨1, by decide⟩ | 5, 2 => ⟨4, by decide⟩ | 5, 3 => ⟨7, by decide⟩ | 5, 4 => ⟨2, by decide⟩ | 5, 5 => ⟨5, by decide⟩ | 5, 6 => ⟨0, by decide⟩ | 5, 7 => ⟨3, by decide⟩
  | 6, 0 => ⟨4, by decide⟩ | 6, 1 => ⟨7, by decide⟩ | 6, 2 => ⟨2, by decide⟩ | 6, 3 => ⟨5, by decide⟩ | 6, 4 => ⟨0, by decide⟩ | 6, 5 => ⟨3, by decide⟩ | 6, 6 => ⟨6, by decide⟩ | 6, 7 => ⟨1, by decide⟩
  | 7, 0 => ⟨2, by decide⟩ | 7, 1 => ⟨5, by decide⟩ | 7, 2 => ⟨0, by decide⟩ | 7, 3 => ⟨3, by decide⟩ | 7, 4 => ⟨6, by decide⟩ | 7, 5 => ⟨1, by decide⟩ | 7, 6 => ⟨4, by decide⟩ | 7, 7 => ⟨7, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model34Magma : Magma (Fin 8) := ⟨model34Op⟩

theorem model34_isShelf : @IsShelf (Fin 8) model34Magma :=
  checkShelfAux_sound model34Op (by decide)

/-- Irreducible shelf model `M35` (`cadical_e48_not_e374_n9`, order `9`). -/
def model35Op (x y : Fin 9) : Fin 9 :=
  match x.val, y.val with
  | 0, 0 => ⟨1, by decide⟩ | 0, 1 => ⟨2, by decide⟩ | 0, 2 => ⟨0, by decide⟩ | 0, 3 => ⟨2, by decide⟩ | 0, 4 => ⟨2, by decide⟩ | 0, 5 => ⟨1, by decide⟩ | 0, 6 => ⟨0, by decide⟩ | 0, 7 => ⟨0, by decide⟩ | 0, 8 => ⟨1, by decide⟩
  | 1, 0 => ⟨1, by decide⟩ | 1, 1 => ⟨2, by decide⟩ | 1, 2 => ⟨0, by decide⟩ | 1, 3 => ⟨7, by decide⟩ | 1, 4 => ⟨2, by decide⟩ | 1, 5 => ⟨4, by decide⟩ | 1, 6 => ⟨8, by decide⟩ | 1, 7 => ⟨0, by decide⟩ | 1, 8 => ⟨1, by decide⟩
  | 2, 0 => ⟨1, by decide⟩ | 2, 1 => ⟨2, by decide⟩ | 2, 2 => ⟨0, by decide⟩ | 2, 3 => ⟨2, by decide⟩ | 2, 4 => ⟨2, by decide⟩ | 2, 5 => ⟨1, by decide⟩ | 2, 6 => ⟨0, by decide⟩ | 2, 7 => ⟨0, by decide⟩ | 2, 8 => ⟨1, by decide⟩
  | 3, 0 => ⟨3, by decide⟩ | 3, 1 => ⟨6, by decide⟩ | 3, 2 => ⟨5, by decide⟩ | 3, 3 => ⟨6, by decide⟩ | 3, 4 => ⟨6, by decide⟩ | 3, 5 => ⟨3, by decide⟩ | 3, 6 => ⟨5, by decide⟩ | 3, 7 => ⟨5, by decide⟩ | 3, 8 => ⟨3, by decide⟩
  | 4, 0 => ⟨4, by decide⟩ | 4, 1 => ⟨7, by decide⟩ | 4, 2 => ⟨8, by decide⟩ | 4, 3 => ⟨2, by decide⟩ | 4, 4 => ⟨7, by decide⟩ | 4, 5 => ⟨1, by decide⟩ | 4, 6 => ⟨0, by decide⟩ | 4, 7 => ⟨8, by decide⟩ | 4, 8 => ⟨4, by decide⟩
  | 5, 0 => ⟨3, by decide⟩ | 5, 1 => ⟨6, by decide⟩ | 5, 2 => ⟨5, by decide⟩ | 5, 3 => ⟨6, by decide⟩ | 5, 4 => ⟨6, by decide⟩ | 5, 5 => ⟨3, by decide⟩ | 5, 6 => ⟨5, by decide⟩ | 5, 7 => ⟨5, by decide⟩ | 5, 8 => ⟨3, by decide⟩
  | 6, 0 => ⟨3, by decide⟩ | 6, 1 => ⟨6, by decide⟩ | 6, 2 => ⟨5, by decide⟩ | 6, 3 => ⟨6, by decide⟩ | 6, 4 => ⟨6, by decide⟩ | 6, 5 => ⟨3, by decide⟩ | 6, 6 => ⟨5, by decide⟩ | 6, 7 => ⟨5, by decide⟩ | 6, 8 => ⟨3, by decide⟩
  | 7, 0 => ⟨4, by decide⟩ | 7, 1 => ⟨7, by decide⟩ | 7, 2 => ⟨8, by decide⟩ | 7, 3 => ⟨2, by decide⟩ | 7, 4 => ⟨7, by decide⟩ | 7, 5 => ⟨1, by decide⟩ | 7, 6 => ⟨0, by decide⟩ | 7, 7 => ⟨8, by decide⟩ | 7, 8 => ⟨4, by decide⟩
  | 8, 0 => ⟨4, by decide⟩ | 8, 1 => ⟨7, by decide⟩ | 8, 2 => ⟨8, by decide⟩ | 8, 3 => ⟨2, by decide⟩ | 8, 4 => ⟨7, by decide⟩ | 8, 5 => ⟨1, by decide⟩ | 8, 6 => ⟨0, by decide⟩ | 8, 7 => ⟨8, by decide⟩ | 8, 8 => ⟨4, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible] def model35Magma : Magma (Fin 9) := ⟨model35Op⟩

theorem model35_isShelf : @IsShelf (Fin 9) model35Magma :=
  checkShelfAux_sound model35Op (by decide)

theorem model0_sat_Eq0 : @Eq0 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll1_sound (fun x => x = x) (by decide)
theorem model0_sat_Eq37 : @Eq37 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ y)) (by decide)
theorem model0_sat_Eq38 : @Eq38 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ x)) (by decide)
theorem model0_sat_Eq39 : @Eq39 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ y)) (by decide)
theorem model0_sat_Eq40 : @Eq40 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (y ▷ z)) (by decide)
theorem model0_sat_Eq42 : @Eq42 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ x)) (by decide)
theorem model0_sat_Eq306 : @Eq306 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll1_sound (fun x => (x ▷ x) = (x ▷ (x ▷ x))) (by decide)
theorem model0_sat_Eq307 : @Eq307 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (x ▷ y))) (by decide)
theorem model0_sat_Eq308 : @Eq308 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ x))) (by decide)
theorem model0_sat_Eq309 : @Eq309 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ y))) (by decide)
theorem model0_sat_Eq310 : @Eq310 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (x ▷ (y ▷ z))) (by decide)
theorem model0_sat_Eq311 : @Eq311 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (x ▷ x))) (by decide)
theorem model0_sat_Eq312 : @Eq312 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (x ▷ y))) (by decide)
theorem model0_sat_Eq313 : @Eq313 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (y ▷ (x ▷ z))) (by decide)
theorem model0_sat_Eq314 : @Eq314 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (y ▷ x))) (by decide)
theorem model0_sat_Eq317 : @Eq317 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (y ▷ (z ▷ x))) (by decide)
theorem model0_sat_Eq322 : @Eq322 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (x ▷ y))) (by decide)
theorem model0_sat_Eq324 : @Eq324 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ x))) (by decide)
theorem model0_sat_Eq325 : @Eq325 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ y))) (by decide)
theorem model0_sat_Eq326 : @Eq326 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = (x ▷ (y ▷ z))) (by decide)
theorem model0_sat_Eq328 : @Eq328 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = (x ▷ (z ▷ y))) (by decide)
theorem model0_sat_Eq331 : @Eq331 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (x ▷ x))) (by decide)
theorem model0_sat_Eq332 : @Eq332 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (x ▷ y))) (by decide)
theorem model0_sat_Eq334 : @Eq334 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (y ▷ x))) (by decide)
theorem model0_sat_Eq335 : @Eq335 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (y ▷ y))) (by decide)
theorem model0_sat_Eq358 : @Eq358 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll1_sound (fun x => (x ▷ x) = ((x ▷ x) ▷ x)) (by decide)
theorem model0_sat_Eq359 : @Eq359 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ x) ▷ y)) (by decide)
theorem model0_sat_Eq360 : @Eq360 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ x)) (by decide)
theorem model0_sat_Eq361 : @Eq361 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ y)) (by decide)
theorem model0_sat_Eq362 : @Eq362 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((x ▷ y) ▷ z)) (by decide)
theorem model0_sat_Eq363 : @Eq363 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ x)) (by decide)
theorem model0_sat_Eq364 : @Eq364 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ y)) (by decide)
theorem model0_sat_Eq365 : @Eq365 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ x) ▷ z)) (by decide)
theorem model0_sat_Eq366 : @Eq366 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ x)) (by decide)
theorem model0_sat_Eq367 : @Eq367 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ y)) (by decide)
theorem model0_sat_Eq369 : @Eq369 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ x)) (by decide)
theorem model0_sat_Eq370 : @Eq370 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ y)) (by decide)
theorem model0_sat_Eq371 : @Eq371 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ z)) (by decide)
theorem model0_sat_Eq374 : @Eq374 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ x) ▷ y)) (by decide)
theorem model0_sat_Eq377 : @Eq377 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ y) ▷ y)) (by decide)
theorem model0_sat_Eq378 : @Eq378 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((x ▷ y) ▷ z)) (by decide)
theorem model0_sat_Eq380 : @Eq380 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((x ▷ z) ▷ y)) (by decide)
theorem model0_sat_Eq383 : @Eq383 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ x)) (by decide)
theorem model0_sat_Eq384 : @Eq384 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ y)) (by decide)
theorem model0_sat_Eq394 : @Eq394 (Fin 2) model0Magma := by
  letI : Magma (Fin 2) := model0Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((z ▷ x) ▷ y)) (by decide)
theorem model1_sat_Eq0 : @Eq0 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll1_sound (fun x => x = x) (by decide)
theorem model1_sat_Eq2 : @Eq2 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll1_sound (fun x => x = (x ▷ x)) (by decide)
theorem model1_sat_Eq7 : @Eq7 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ x))) (by decide)
theorem model1_sat_Eq22 : @Eq22 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll1_sound (fun x => x = ((x ▷ x) ▷ x)) (by decide)
theorem model1_sat_Eq42 : @Eq42 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ x)) (by decide)
theorem model1_sat_Eq46 : @Eq46 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ (x ▷ x)))) (by decide)
theorem model1_sat_Eq202 : @Eq202 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll1_sound (fun x => x = ((x ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model1_sat_Eq306 : @Eq306 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll1_sound (fun x => (x ▷ x) = (x ▷ (x ▷ x))) (by decide)
theorem model1_sat_Eq322 : @Eq322 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (x ▷ y))) (by decide)
theorem model1_sat_Eq324 : @Eq324 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ x))) (by decide)
theorem model1_sat_Eq325 : @Eq325 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ y))) (by decide)
theorem model1_sat_Eq331 : @Eq331 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (x ▷ x))) (by decide)
theorem model1_sat_Eq332 : @Eq332 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (x ▷ y))) (by decide)
theorem model1_sat_Eq334 : @Eq334 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (y ▷ x))) (by decide)
theorem model1_sat_Eq358 : @Eq358 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll1_sound (fun x => (x ▷ x) = ((x ▷ x) ▷ x)) (by decide)
theorem model1_sat_Eq374 : @Eq374 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ x) ▷ y)) (by decide)
theorem model1_sat_Eq377 : @Eq377 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ y) ▷ y)) (by decide)
theorem model1_sat_Eq383 : @Eq383 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ x)) (by decide)
theorem model1_sat_Eq384 : @Eq384 (Fin 2) model1Magma := by
  letI : Magma (Fin 2) := model1Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ y)) (by decide)
theorem model2_sat_Eq0 : @Eq0 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll1_sound (fun x => x = x) (by decide)
theorem model2_sat_Eq2 : @Eq2 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll1_sound (fun x => x = (x ▷ x)) (by decide)
theorem model2_sat_Eq3 : @Eq3 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ y)) (by decide)
theorem model2_sat_Eq7 : @Eq7 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ x))) (by decide)
theorem model2_sat_Eq8 : @Eq8 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ y))) (by decide)
theorem model2_sat_Eq9 : @Eq9 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ x))) (by decide)
theorem model2_sat_Eq22 : @Eq22 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll1_sound (fun x => x = ((x ▷ x) ▷ x)) (by decide)
theorem model2_sat_Eq24 : @Eq24 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ x)) (by decide)
theorem model2_sat_Eq25 : @Eq25 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ y)) (by decide)
theorem model2_sat_Eq37 : @Eq37 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ y)) (by decide)
theorem model2_sat_Eq46 : @Eq46 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ (x ▷ x)))) (by decide)
theorem model2_sat_Eq47 : @Eq47 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (x ▷ y)))) (by decide)
theorem model2_sat_Eq48 : @Eq48 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model2_sat_Eq51 : @Eq51 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (x ▷ x)))) (by decide)
theorem model2_sat_Eq52 : @Eq52 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (x ▷ y)))) (by decide)
theorem model2_sat_Eq54 : @Eq54 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (y ▷ x)))) (by decide)
theorem model2_sat_Eq100 : @Eq100 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model2_sat_Eq101 : @Eq101 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ y))) (by decide)
theorem model2_sat_Eq103 : @Eq103 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model2_sat_Eq158 : @Eq158 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ (y ▷ x))) (by decide)
theorem model2_sat_Eq160 : @Eq160 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => x = ((x ▷ y) ▷ (y ▷ z))) (by decide)
theorem model2_sat_Eq161 : @Eq161 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => x = ((x ▷ y) ▷ (z ▷ x))) (by decide)
theorem model2_sat_Eq202 : @Eq202 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll1_sound (fun x => x = ((x ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model2_sat_Eq204 : @Eq204 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (x ▷ y)) ▷ x)) (by decide)
theorem model2_sat_Eq205 : @Eq205 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (x ▷ y)) ▷ y)) (by decide)
theorem model2_sat_Eq207 : @Eq207 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model2_sat_Eq208 : @Eq208 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ x)) ▷ y)) (by decide)
theorem model2_sat_Eq210 : @Eq210 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model2_sat_Eq256 : @Eq256 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ x) ▷ y) ▷ x)) (by decide)
theorem model2_sat_Eq259 : @Eq259 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ x) ▷ x)) (by decide)
theorem model2_sat_Eq262 : @Eq262 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ y) ▷ x)) (by decide)
theorem model2_sat_Eq263 : @Eq263 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ y) ▷ y)) (by decide)
theorem model2_sat_Eq265 : @Eq265 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => x = (((x ▷ y) ▷ z) ▷ x)) (by decide)
theorem model2_sat_Eq306 : @Eq306 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll1_sound (fun x => (x ▷ x) = (x ▷ (x ▷ x))) (by decide)
theorem model2_sat_Eq307 : @Eq307 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (x ▷ y))) (by decide)
theorem model2_sat_Eq308 : @Eq308 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ x))) (by decide)
theorem model2_sat_Eq309 : @Eq309 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ y))) (by decide)
theorem model2_sat_Eq310 : @Eq310 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (x ▷ (y ▷ z))) (by decide)
theorem model2_sat_Eq322 : @Eq322 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (x ▷ y))) (by decide)
theorem model2_sat_Eq324 : @Eq324 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ x))) (by decide)
theorem model2_sat_Eq325 : @Eq325 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ y))) (by decide)
theorem model2_sat_Eq326 : @Eq326 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = (x ▷ (y ▷ z))) (by decide)
theorem model2_sat_Eq328 : @Eq328 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = (x ▷ (z ▷ y))) (by decide)
theorem model2_sat_Eq358 : @Eq358 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll1_sound (fun x => (x ▷ x) = ((x ▷ x) ▷ x)) (by decide)
theorem model2_sat_Eq359 : @Eq359 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ x) ▷ y)) (by decide)
theorem model2_sat_Eq360 : @Eq360 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ x)) (by decide)
theorem model2_sat_Eq361 : @Eq361 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ y)) (by decide)
theorem model2_sat_Eq362 : @Eq362 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((x ▷ y) ▷ z)) (by decide)
theorem model2_sat_Eq374 : @Eq374 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ x) ▷ y)) (by decide)
theorem model2_sat_Eq377 : @Eq377 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ y) ▷ y)) (by decide)
theorem model2_sat_Eq378 : @Eq378 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((x ▷ y) ▷ z)) (by decide)
theorem model2_sat_Eq380 : @Eq380 (Fin 2) model2Magma := by
  letI : Magma (Fin 2) := model2Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((x ▷ z) ▷ y)) (by decide)
theorem model3_sat_Eq0 : @Eq0 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll1_sound (fun x => x = x) (by decide)
theorem model3_sat_Eq22 : @Eq22 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll1_sound (fun x => x = ((x ▷ x) ▷ x)) (by decide)
theorem model3_sat_Eq24 : @Eq24 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ x)) (by decide)
theorem model3_sat_Eq30 : @Eq30 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ y) ▷ x)) (by decide)
theorem model3_sat_Eq39 : @Eq39 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ y)) (by decide)
theorem model3_sat_Eq202 : @Eq202 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll1_sound (fun x => x = ((x ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model3_sat_Eq204 : @Eq204 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (x ▷ y)) ▷ x)) (by decide)
theorem model3_sat_Eq207 : @Eq207 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model3_sat_Eq210 : @Eq210 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model3_sat_Eq217 : @Eq217 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model3_sat_Eq220 : @Eq220 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (x ▷ y)) ▷ x)) (by decide)
theorem model3_sat_Eq223 : @Eq223 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll3_sound (fun x y z => x = ((y ▷ (x ▷ z)) ▷ x)) (by decide)
theorem model3_sat_Eq230 : @Eq230 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model3_sat_Eq306 : @Eq306 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll1_sound (fun x => (x ▷ x) = (x ▷ (x ▷ x))) (by decide)
theorem model3_sat_Eq308 : @Eq308 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ x))) (by decide)
theorem model3_sat_Eq309 : @Eq309 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ y))) (by decide)
theorem model3_sat_Eq311 : @Eq311 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (x ▷ x))) (by decide)
theorem model3_sat_Eq312 : @Eq312 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (x ▷ y))) (by decide)
theorem model3_sat_Eq322 : @Eq322 (Fin 2) model3Magma := by
  letI : Magma (Fin 2) := model3Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (x ▷ y))) (by decide)
theorem model4_sat_Eq2 : @Eq2 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll1_sound (fun x => x = (x ▷ x)) (by decide)
theorem model4_sat_Eq4 : @Eq4 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ x)) (by decide)
theorem model4_sat_Eq7 : @Eq7 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ x))) (by decide)
theorem model4_sat_Eq9 : @Eq9 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ x))) (by decide)
theorem model4_sat_Eq12 : @Eq12 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ x))) (by decide)
theorem model4_sat_Eq15 : @Eq15 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ x))) (by decide)
theorem model4_sat_Eq24 : @Eq24 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ x)) (by decide)
theorem model4_sat_Eq27 : @Eq27 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ x)) (by decide)
theorem model4_sat_Eq30 : @Eq30 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ y) ▷ x)) (by decide)
theorem model4_sat_Eq38 : @Eq38 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ x)) (by decide)
theorem model4_sat_Eq46 : @Eq46 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ (x ▷ x)))) (by decide)
theorem model4_sat_Eq48 : @Eq48 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model4_sat_Eq51 : @Eq51 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (x ▷ x)))) (by decide)
theorem model4_sat_Eq54 : @Eq54 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (y ▷ x)))) (by decide)
theorem model4_sat_Eq61 : @Eq61 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ (x ▷ x)))) (by decide)
theorem model4_sat_Eq64 : @Eq64 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model4_sat_Eq71 : @Eq71 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ (x ▷ x)))) (by decide)
theorem model4_sat_Eq74 : @Eq74 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ (y ▷ x)))) (by decide)
theorem model4_sat_Eq100 : @Eq100 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model4_sat_Eq103 : @Eq103 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model4_sat_Eq116 : @Eq116 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model4_sat_Eq123 : @Eq123 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model4_sat_Eq137 : @Eq137 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => x = (y ▷ ((z ▷ y) ▷ x))) (by decide)
theorem model4_sat_Eq158 : @Eq158 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ (y ▷ x))) (by decide)
theorem model4_sat_Eq161 : @Eq161 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => x = ((x ▷ y) ▷ (z ▷ x))) (by decide)
theorem model4_sat_Eq165 : @Eq165 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ (x ▷ x))) (by decide)
theorem model4_sat_Eq204 : @Eq204 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (x ▷ y)) ▷ x)) (by decide)
theorem model4_sat_Eq207 : @Eq207 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model4_sat_Eq210 : @Eq210 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model4_sat_Eq217 : @Eq217 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model4_sat_Eq220 : @Eq220 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (x ▷ y)) ▷ x)) (by decide)
theorem model4_sat_Eq223 : @Eq223 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => x = ((y ▷ (x ▷ z)) ▷ x)) (by decide)
theorem model4_sat_Eq227 : @Eq227 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model4_sat_Eq230 : @Eq230 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model4_sat_Eq237 : @Eq237 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => x = ((y ▷ (z ▷ x)) ▷ x)) (by decide)
theorem model4_sat_Eq256 : @Eq256 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ x) ▷ y) ▷ x)) (by decide)
theorem model4_sat_Eq259 : @Eq259 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ x) ▷ x)) (by decide)
theorem model4_sat_Eq262 : @Eq262 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ y) ▷ x)) (by decide)
theorem model4_sat_Eq265 : @Eq265 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => x = (((x ▷ y) ▷ z) ▷ x)) (by decide)
theorem model4_sat_Eq269 : @Eq269 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ x) ▷ x)) (by decide)
theorem model4_sat_Eq272 : @Eq272 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ y) ▷ x)) (by decide)
theorem model4_sat_Eq308 : @Eq308 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ x))) (by decide)
theorem model4_sat_Eq311 : @Eq311 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (x ▷ x))) (by decide)
theorem model4_sat_Eq314 : @Eq314 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (y ▷ x))) (by decide)
theorem model4_sat_Eq317 : @Eq317 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (y ▷ (z ▷ x))) (by decide)
theorem model4_sat_Eq325 : @Eq325 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ y))) (by decide)
theorem model4_sat_Eq328 : @Eq328 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = (x ▷ (z ▷ y))) (by decide)
theorem model4_sat_Eq332 : @Eq332 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (x ▷ y))) (by decide)
theorem model4_sat_Eq335 : @Eq335 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (y ▷ y))) (by decide)
theorem model4_sat_Eq358 : @Eq358 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll1_sound (fun x => (x ▷ x) = ((x ▷ x) ▷ x)) (by decide)
theorem model4_sat_Eq360 : @Eq360 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ x)) (by decide)
theorem model4_sat_Eq363 : @Eq363 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ x)) (by decide)
theorem model4_sat_Eq366 : @Eq366 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ x)) (by decide)
theorem model4_sat_Eq369 : @Eq369 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ x)) (by decide)
theorem model4_sat_Eq374 : @Eq374 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ x) ▷ y)) (by decide)
theorem model4_sat_Eq377 : @Eq377 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ y) ▷ y)) (by decide)
theorem model4_sat_Eq380 : @Eq380 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((x ▷ z) ▷ y)) (by decide)
theorem model4_sat_Eq384 : @Eq384 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ y)) (by decide)
theorem model4_sat_Eq394 : @Eq394 (Fin 2) model4Magma := by
  letI : Magma (Fin 2) := model4Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((z ▷ x) ▷ y)) (by decide)
theorem model5_sat_Eq0 : @Eq0 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll1_sound (fun x => x = x) (by decide)
theorem model5_sat_Eq7 : @Eq7 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ x))) (by decide)
theorem model5_sat_Eq9 : @Eq9 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ x))) (by decide)
theorem model5_sat_Eq12 : @Eq12 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ x))) (by decide)
theorem model5_sat_Eq15 : @Eq15 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ x))) (by decide)
theorem model5_sat_Eq38 : @Eq38 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ x)) (by decide)
theorem model5_sat_Eq100 : @Eq100 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model5_sat_Eq103 : @Eq103 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model5_sat_Eq116 : @Eq116 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model5_sat_Eq123 : @Eq123 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model5_sat_Eq137 : @Eq137 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll3_sound (fun x y z => x = (y ▷ ((z ▷ y) ▷ x))) (by decide)
theorem model5_sat_Eq158 : @Eq158 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ (y ▷ x))) (by decide)
theorem model5_sat_Eq161 : @Eq161 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll3_sound (fun x y z => x = ((x ▷ y) ▷ (z ▷ x))) (by decide)
theorem model5_sat_Eq165 : @Eq165 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ (x ▷ x))) (by decide)
theorem model5_sat_Eq358 : @Eq358 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll1_sound (fun x => (x ▷ x) = ((x ▷ x) ▷ x)) (by decide)
theorem model5_sat_Eq360 : @Eq360 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ x)) (by decide)
theorem model5_sat_Eq363 : @Eq363 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ x)) (by decide)
theorem model5_sat_Eq366 : @Eq366 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ x)) (by decide)
theorem model5_sat_Eq369 : @Eq369 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ x)) (by decide)
theorem model5_sat_Eq374 : @Eq374 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ x) ▷ y)) (by decide)
theorem model5_sat_Eq377 : @Eq377 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ y) ▷ y)) (by decide)
theorem model5_sat_Eq380 : @Eq380 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((x ▷ z) ▷ y)) (by decide)
theorem model5_sat_Eq384 : @Eq384 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ y)) (by decide)
theorem model5_sat_Eq394 : @Eq394 (Fin 2) model5Magma := by
  letI : Magma (Fin 2) := model5Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((z ▷ x) ▷ y)) (by decide)
theorem model6_sat_Eq42 : @Eq42 (Fin 3) model6Magma := by
  letI : Magma (Fin 3) := model6Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ x)) (by decide)
theorem model7_sat_Eq2 : @Eq2 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll1_sound (fun x => x = (x ▷ x)) (by decide)
theorem model7_sat_Eq7 : @Eq7 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ x))) (by decide)
theorem model7_sat_Eq13 : @Eq13 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ y))) (by decide)
theorem model7_sat_Eq15 : @Eq15 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ x))) (by decide)
theorem model7_sat_Eq22 : @Eq22 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll1_sound (fun x => x = ((x ▷ x) ▷ x)) (by decide)
theorem model7_sat_Eq25 : @Eq25 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ y)) (by decide)
theorem model7_sat_Eq46 : @Eq46 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ (x ▷ x)))) (by decide)
theorem model7_sat_Eq52 : @Eq52 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (x ▷ y)))) (by decide)
theorem model7_sat_Eq54 : @Eq54 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (y ▷ x)))) (by decide)
theorem model7_sat_Eq71 : @Eq71 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ (x ▷ x)))) (by decide)
theorem model7_sat_Eq101 : @Eq101 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ y))) (by decide)
theorem model7_sat_Eq202 : @Eq202 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll1_sound (fun x => x = ((x ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model7_sat_Eq220 : @Eq220 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (x ▷ y)) ▷ x)) (by decide)
theorem model7_sat_Eq227 : @Eq227 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model7_sat_Eq262 : @Eq262 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ y) ▷ x)) (by decide)
theorem model7_sat_Eq272 : @Eq272 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ y) ▷ x)) (by decide)
theorem model7_sat_Eq306 : @Eq306 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll1_sound (fun x => (x ▷ x) = (x ▷ (x ▷ x))) (by decide)
theorem model7_sat_Eq312 : @Eq312 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (x ▷ y))) (by decide)
theorem model7_sat_Eq314 : @Eq314 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (y ▷ x))) (by decide)
theorem model7_sat_Eq325 : @Eq325 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ y))) (by decide)
theorem model7_sat_Eq331 : @Eq331 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (x ▷ x))) (by decide)
theorem model7_sat_Eq358 : @Eq358 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll1_sound (fun x => (x ▷ x) = ((x ▷ x) ▷ x)) (by decide)
theorem model7_sat_Eq361 : @Eq361 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ y)) (by decide)
theorem model7_sat_Eq364 : @Eq364 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ y)) (by decide)
theorem model7_sat_Eq374 : @Eq374 (Fin 3) model7Magma := by
  letI : Magma (Fin 3) := model7Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ x) ▷ y)) (by decide)
theorem model8_sat_Eq46 : @Eq46 (Fin 3) model8Magma := by
  letI : Magma (Fin 3) := model8Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ (x ▷ x)))) (by decide)
theorem model8_sat_Eq48 : @Eq48 (Fin 3) model8Magma := by
  letI : Magma (Fin 3) := model8Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model8_sat_Eq51 : @Eq51 (Fin 3) model8Magma := by
  letI : Magma (Fin 3) := model8Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (x ▷ x)))) (by decide)
theorem model8_sat_Eq54 : @Eq54 (Fin 3) model8Magma := by
  letI : Magma (Fin 3) := model8Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (y ▷ x)))) (by decide)
theorem model8_sat_Eq61 : @Eq61 (Fin 3) model8Magma := by
  letI : Magma (Fin 3) := model8Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ (x ▷ x)))) (by decide)
theorem model8_sat_Eq64 : @Eq64 (Fin 3) model8Magma := by
  letI : Magma (Fin 3) := model8Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model8_sat_Eq71 : @Eq71 (Fin 3) model8Magma := by
  letI : Magma (Fin 3) := model8Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ (x ▷ x)))) (by decide)
theorem model8_sat_Eq74 : @Eq74 (Fin 3) model8Magma := by
  letI : Magma (Fin 3) := model8Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ (y ▷ x)))) (by decide)
theorem model9_sat_Eq8 : @Eq8 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ y))) (by decide)
theorem model9_sat_Eq47 : @Eq47 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (x ▷ y)))) (by decide)
theorem model9_sat_Eq48 : @Eq48 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model9_sat_Eq100 : @Eq100 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model9_sat_Eq101 : @Eq101 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ y))) (by decide)
theorem model9_sat_Eq204 : @Eq204 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (x ▷ y)) ▷ x)) (by decide)
theorem model9_sat_Eq307 : @Eq307 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (x ▷ y))) (by decide)
theorem model9_sat_Eq324 : @Eq324 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ x))) (by decide)
theorem model9_sat_Eq326 : @Eq326 (Fin 3) model9Magma := by
  letI : Magma (Fin 3) := model9Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = (x ▷ (y ▷ z))) (by decide)
theorem model10_sat_Eq8 : @Eq8 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ y))) (by decide)
theorem model10_sat_Eq25 : @Eq25 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ y)) (by decide)
theorem model10_sat_Eq47 : @Eq47 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (x ▷ y)))) (by decide)
theorem model10_sat_Eq48 : @Eq48 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model10_sat_Eq100 : @Eq100 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model10_sat_Eq158 : @Eq158 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ (y ▷ x))) (by decide)
theorem model10_sat_Eq160 : @Eq160 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll3_sound (fun x y z => x = ((x ▷ y) ▷ (y ▷ z))) (by decide)
theorem model10_sat_Eq208 : @Eq208 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ x)) ▷ y)) (by decide)
theorem model10_sat_Eq262 : @Eq262 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ y) ▷ x)) (by decide)
theorem model10_sat_Eq307 : @Eq307 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (x ▷ y))) (by decide)
theorem model10_sat_Eq324 : @Eq324 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ x))) (by decide)
theorem model10_sat_Eq326 : @Eq326 (Fin 3) model10Magma := by
  letI : Magma (Fin 3) := model10Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = (x ▷ (y ▷ z))) (by decide)
theorem model11_sat_Eq39 : @Eq39 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ y)) (by decide)
theorem model11_sat_Eq307 : @Eq307 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (x ▷ y))) (by decide)
theorem model11_sat_Eq308 : @Eq308 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ x))) (by decide)
theorem model11_sat_Eq309 : @Eq309 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (y ▷ y))) (by decide)
theorem model11_sat_Eq310 : @Eq310 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (x ▷ (y ▷ z))) (by decide)
theorem model11_sat_Eq311 : @Eq311 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (x ▷ x))) (by decide)
theorem model11_sat_Eq313 : @Eq313 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (y ▷ (x ▷ z))) (by decide)
theorem model11_sat_Eq314 : @Eq314 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (y ▷ x))) (by decide)
theorem model11_sat_Eq317 : @Eq317 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (y ▷ (z ▷ x))) (by decide)
theorem model11_sat_Eq358 : @Eq358 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll1_sound (fun x => (x ▷ x) = ((x ▷ x) ▷ x)) (by decide)
theorem model11_sat_Eq359 : @Eq359 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ x) ▷ y)) (by decide)
theorem model11_sat_Eq360 : @Eq360 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ x)) (by decide)
theorem model11_sat_Eq364 : @Eq364 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ y)) (by decide)
theorem model11_sat_Eq366 : @Eq366 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ x)) (by decide)
theorem model11_sat_Eq367 : @Eq367 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ y)) (by decide)
theorem model11_sat_Eq370 : @Eq370 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ y)) (by decide)
theorem model11_sat_Eq377 : @Eq377 (Fin 3) model11Magma := by
  letI : Magma (Fin 3) := model11Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((x ▷ y) ▷ y)) (by decide)
theorem model12_sat_Eq307 : @Eq307 (Fin 3) model12Magma := by
  letI : Magma (Fin 3) := model12Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (x ▷ (x ▷ y))) (by decide)
theorem model12_sat_Eq310 : @Eq310 (Fin 3) model12Magma := by
  letI : Magma (Fin 3) := model12Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (x ▷ (y ▷ z))) (by decide)
theorem model12_sat_Eq313 : @Eq313 (Fin 3) model12Magma := by
  letI : Magma (Fin 3) := model12Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (y ▷ (x ▷ z))) (by decide)
theorem model12_sat_Eq314 : @Eq314 (Fin 3) model12Magma := by
  letI : Magma (Fin 3) := model12Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = (y ▷ (y ▷ x))) (by decide)
theorem model12_sat_Eq317 : @Eq317 (Fin 3) model12Magma := by
  letI : Magma (Fin 3) := model12Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = (y ▷ (z ▷ x))) (by decide)
theorem model13_sat_Eq9 : @Eq9 (Fin 3) model13Magma := by
  letI : Magma (Fin 3) := model13Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ x))) (by decide)
theorem model13_sat_Eq51 : @Eq51 (Fin 3) model13Magma := by
  letI : Magma (Fin 3) := model13Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (x ▷ x)))) (by decide)
theorem model13_sat_Eq103 : @Eq103 (Fin 3) model13Magma := by
  letI : Magma (Fin 3) := model13Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model13_sat_Eq256 : @Eq256 (Fin 3) model13Magma := by
  letI : Magma (Fin 3) := model13Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ x) ▷ y) ▷ x)) (by decide)
theorem model13_sat_Eq259 : @Eq259 (Fin 3) model13Magma := by
  letI : Magma (Fin 3) := model13Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ x) ▷ x)) (by decide)
theorem model14_sat_Eq30 : @Eq30 (Fin 3) model14Magma := by
  letI : Magma (Fin 3) := model14Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ y) ▷ x)) (by decide)
theorem model14_sat_Eq207 : @Eq207 (Fin 3) model14Magma := by
  letI : Magma (Fin 3) := model14Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model14_sat_Eq210 : @Eq210 (Fin 3) model14Magma := by
  letI : Magma (Fin 3) := model14Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model14_sat_Eq217 : @Eq217 (Fin 3) model14Magma := by
  letI : Magma (Fin 3) := model14Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model14_sat_Eq230 : @Eq230 (Fin 3) model14Magma := by
  letI : Magma (Fin 3) := model14Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model15_sat_Eq27 : @Eq27 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ x)) (by decide)
theorem model15_sat_Eq64 : @Eq64 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model15_sat_Eq103 : @Eq103 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model15_sat_Eq116 : @Eq116 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model15_sat_Eq137 : @Eq137 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll3_sound (fun x y z => x = (y ▷ ((z ▷ y) ▷ x))) (by decide)
theorem model15_sat_Eq158 : @Eq158 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ y) ▷ (y ▷ x))) (by decide)
theorem model15_sat_Eq165 : @Eq165 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ (x ▷ x))) (by decide)
theorem model15_sat_Eq207 : @Eq207 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model15_sat_Eq217 : @Eq217 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model15_sat_Eq227 : @Eq227 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model15_sat_Eq237 : @Eq237 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll3_sound (fun x y z => x = ((y ▷ (z ▷ x)) ▷ x)) (by decide)
theorem model15_sat_Eq259 : @Eq259 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ x) ▷ x)) (by decide)
theorem model15_sat_Eq269 : @Eq269 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ x) ▷ x)) (by decide)
theorem model15_sat_Eq332 : @Eq332 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (x ▷ y))) (by decide)
theorem model15_sat_Eq363 : @Eq363 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ x)) (by decide)
theorem model15_sat_Eq384 : @Eq384 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ y)) (by decide)
theorem model15_sat_Eq394 : @Eq394 (Fin 3) model15Magma := by
  letI : Magma (Fin 3) := model15Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((z ▷ x) ▷ y)) (by decide)
theorem model16_sat_Eq202 : @Eq202 (Fin 4) model16Magma := by
  letI : Magma (Fin 4) := model16Magma
  exact checkAll1_sound (fun x => x = ((x ▷ (x ▷ x)) ▷ x)) (by decide)
theorem model16_sat_Eq210 : @Eq210 (Fin 4) model16Magma := by
  letI : Magma (Fin 4) := model16Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model16_sat_Eq230 : @Eq230 (Fin 4) model16Magma := by
  letI : Magma (Fin 4) := model16Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model17_sat_Eq27 : @Eq27 (Fin 4) model17Magma := by
  letI : Magma (Fin 4) := model17Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ x)) (by decide)
theorem model17_sat_Eq103 : @Eq103 (Fin 4) model17Magma := by
  letI : Magma (Fin 4) := model17Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model17_sat_Eq165 : @Eq165 (Fin 4) model17Magma := by
  letI : Magma (Fin 4) := model17Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ (x ▷ x))) (by decide)
theorem model17_sat_Eq227 : @Eq227 (Fin 4) model17Magma := by
  letI : Magma (Fin 4) := model17Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ x)) ▷ x)) (by decide)
theorem model17_sat_Eq237 : @Eq237 (Fin 4) model17Magma := by
  letI : Magma (Fin 4) := model17Magma
  exact checkAll3_sound (fun x y z => x = ((y ▷ (z ▷ x)) ▷ x)) (by decide)
theorem model17_sat_Eq259 : @Eq259 (Fin 4) model17Magma := by
  letI : Magma (Fin 4) := model17Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ x) ▷ x)) (by decide)
theorem model17_sat_Eq269 : @Eq269 (Fin 4) model17Magma := by
  letI : Magma (Fin 4) := model17Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ x) ▷ x)) (by decide)
theorem model17_sat_Eq363 : @Eq363 (Fin 4) model17Magma := by
  letI : Magma (Fin 4) := model17Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ x)) (by decide)
theorem model18_sat_Eq359 : @Eq359 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ x) ▷ y)) (by decide)
theorem model18_sat_Eq360 : @Eq360 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ x)) (by decide)
theorem model18_sat_Eq361 : @Eq361 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ y) ▷ y)) (by decide)
theorem model18_sat_Eq362 : @Eq362 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((x ▷ y) ▷ z)) (by decide)
theorem model18_sat_Eq363 : @Eq363 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ x)) (by decide)
theorem model18_sat_Eq365 : @Eq365 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ x) ▷ z)) (by decide)
theorem model18_sat_Eq366 : @Eq366 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ x)) (by decide)
theorem model18_sat_Eq367 : @Eq367 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ y)) (by decide)
theorem model18_sat_Eq369 : @Eq369 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ x)) (by decide)
theorem model18_sat_Eq370 : @Eq370 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ y)) (by decide)
theorem model18_sat_Eq371 : @Eq371 (Fin 4) model18Magma := by
  letI : Magma (Fin 4) := model18Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ z)) (by decide)
theorem model19_sat_Eq324 : @Eq324 (Fin 4) model19Magma := by
  letI : Magma (Fin 4) := model19Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ x))) (by decide)
theorem model19_sat_Eq325 : @Eq325 (Fin 4) model19Magma := by
  letI : Magma (Fin 4) := model19Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (x ▷ (y ▷ y))) (by decide)
theorem model19_sat_Eq326 : @Eq326 (Fin 4) model19Magma := by
  letI : Magma (Fin 4) := model19Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = (x ▷ (y ▷ z))) (by decide)
theorem model19_sat_Eq359 : @Eq359 (Fin 4) model19Magma := by
  letI : Magma (Fin 4) := model19Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((x ▷ x) ▷ y)) (by decide)
theorem model19_sat_Eq378 : @Eq378 (Fin 4) model19Magma := by
  letI : Magma (Fin 4) := model19Magma
  exact checkAll3_sound (fun x y z => (x ▷ y) = ((x ▷ y) ▷ z)) (by decide)
theorem model20_sat_Eq47 : @Eq47 (Fin 4) model20Magma := by
  letI : Magma (Fin 4) := model20Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (x ▷ y)))) (by decide)
theorem model21_sat_Eq13 : @Eq13 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ y))) (by decide)
theorem model21_sat_Eq52 : @Eq52 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (y ▷ (x ▷ y)))) (by decide)
theorem model21_sat_Eq74 : @Eq74 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ (y ▷ x)))) (by decide)
theorem model21_sat_Eq123 : @Eq123 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model21_sat_Eq205 : @Eq205 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (x ▷ y)) ▷ y)) (by decide)
theorem model21_sat_Eq263 : @Eq263 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ y) ▷ y)) (by decide)
theorem model21_sat_Eq272 : @Eq272 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ y) ▷ x)) (by decide)
theorem model21_sat_Eq334 : @Eq334 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (y ▷ x))) (by decide)
theorem model21_sat_Eq364 : @Eq364 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ x) ▷ y)) (by decide)
theorem model21_sat_Eq383 : @Eq383 (Fin 4) model21Magma := by
  letI : Magma (Fin 4) := model21Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ x)) (by decide)
theorem model22_sat_Eq64 : @Eq64 (Fin 5) model22Magma := by
  letI : Magma (Fin 5) := model22Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ (y ▷ x)))) (by decide)
theorem model22_sat_Eq72 : @Eq72 (Fin 5) model22Magma := by
  letI : Magma (Fin 5) := model22Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ (x ▷ y)))) (by decide)
theorem model22_sat_Eq116 : @Eq116 (Fin 5) model22Magma := by
  letI : Magma (Fin 5) := model22Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model22_sat_Eq166 : @Eq166 (Fin 5) model22Magma := by
  letI : Magma (Fin 5) := model22Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ (x ▷ y))) (by decide)
theorem model22_sat_Eq334 : @Eq334 (Fin 5) model22Magma := by
  letI : Magma (Fin 5) := model22Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = (y ▷ (y ▷ x))) (by decide)
theorem model23_sat_Eq62 : @Eq62 (Fin 5) model23Magma := by
  letI : Magma (Fin 5) := model23Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ (x ▷ y)))) (by decide)
theorem model23_sat_Eq123 : @Eq123 (Fin 5) model23Magma := by
  letI : Magma (Fin 5) := model23Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model23_sat_Eq205 : @Eq205 (Fin 5) model23Magma := by
  letI : Magma (Fin 5) := model23Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (x ▷ y)) ▷ y)) (by decide)
theorem model23_sat_Eq208 : @Eq208 (Fin 5) model23Magma := by
  letI : Magma (Fin 5) := model23Magma
  exact checkAll2_sound (fun x y => x = ((x ▷ (y ▷ x)) ▷ y)) (by decide)
theorem model23_sat_Eq270 : @Eq270 (Fin 5) model23Magma := by
  letI : Magma (Fin 5) := model23Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ x) ▷ y)) (by decide)
theorem model24_sat_Eq117 : @Eq117 (Fin 5) model24Magma := by
  letI : Magma (Fin 5) := model24Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((x ▷ y) ▷ y))) (by decide)
theorem model24_sat_Eq166 : @Eq166 (Fin 5) model24Magma := by
  letI : Magma (Fin 5) := model24Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ (x ▷ y))) (by decide)
theorem model24_sat_Eq383 : @Eq383 (Fin 5) model24Magma := by
  letI : Magma (Fin 5) := model24Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ x)) (by decide)
theorem model25_sat_Eq7 : @Eq7 (Fin 5) model25Magma := by
  letI : Magma (Fin 5) := model25Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ x))) (by decide)
theorem model25_sat_Eq103 : @Eq103 (Fin 5) model25Magma := by
  letI : Magma (Fin 5) := model25Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((y ▷ x) ▷ x))) (by decide)
theorem model25_sat_Eq165 : @Eq165 (Fin 5) model25Magma := by
  letI : Magma (Fin 5) := model25Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ (x ▷ x))) (by decide)
theorem model25_sat_Eq384 : @Eq384 (Fin 5) model25Magma := by
  letI : Magma (Fin 5) := model25Magma
  exact checkAll2_sound (fun x y => (x ▷ y) = ((y ▷ x) ▷ y)) (by decide)
theorem model26_sat_Eq230 : @Eq230 (Fin 5) model26Magma := by
  letI : Magma (Fin 5) := model26Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ (y ▷ y)) ▷ x)) (by decide)
theorem model27_sat_Eq27 : @Eq27 (Fin 5) model27Magma := by
  letI : Magma (Fin 5) := model27Magma
  exact checkAll2_sound (fun x y => x = ((y ▷ x) ▷ x)) (by decide)
theorem model27_sat_Eq269 : @Eq269 (Fin 5) model27Magma := by
  letI : Magma (Fin 5) := model27Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ x) ▷ x)) (by decide)
theorem model28_sat_Eq366 : @Eq366 (Fin 5) model28Magma := by
  letI : Magma (Fin 5) := model28Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ x)) (by decide)
theorem model28_sat_Eq367 : @Eq367 (Fin 5) model28Magma := by
  letI : Magma (Fin 5) := model28Magma
  exact checkAll2_sound (fun x y => (x ▷ x) = ((y ▷ y) ▷ y)) (by decide)
theorem model28_sat_Eq371 : @Eq371 (Fin 5) model28Magma := by
  letI : Magma (Fin 5) := model28Magma
  exact checkAll3_sound (fun x y z => (x ▷ x) = ((y ▷ z) ▷ z)) (by decide)
theorem model29_sat_Eq100 : @Eq100 (Fin 6) model29Magma := by
  letI : Magma (Fin 6) := model29Magma
  exact checkAll2_sound (fun x y => x = (x ▷ ((x ▷ y) ▷ x))) (by decide)
theorem model30_sat_Eq62 : @Eq62 (Fin 7) model30Magma := by
  letI : Magma (Fin 7) := model30Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (x ▷ (x ▷ y)))) (by decide)
theorem model31_sat_Eq72 : @Eq72 (Fin 7) model31Magma := by
  letI : Magma (Fin 7) := model31Magma
  exact checkAll2_sound (fun x y => x = (y ▷ (y ▷ (x ▷ y)))) (by decide)
theorem model31_sat_Eq117 : @Eq117 (Fin 7) model31Magma := by
  letI : Magma (Fin 7) := model31Magma
  exact checkAll2_sound (fun x y => x = (y ▷ ((x ▷ y) ▷ y))) (by decide)
theorem model31_sat_Eq263 : @Eq263 (Fin 7) model31Magma := by
  letI : Magma (Fin 7) := model31Magma
  exact checkAll2_sound (fun x y => x = (((x ▷ y) ▷ y) ▷ y)) (by decide)
theorem model32_sat_Eq270 : @Eq270 (Fin 7) model32Magma := by
  letI : Magma (Fin 7) := model32Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ x) ▷ y)) (by decide)
theorem model33_sat_Eq47 : @Eq47 (Fin 8) model33Magma := by
  letI : Magma (Fin 8) := model33Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (x ▷ y)))) (by decide)
theorem model34_sat_Eq269 : @Eq269 (Fin 8) model34Magma := by
  letI : Magma (Fin 8) := model34Magma
  exact checkAll2_sound (fun x y => x = (((y ▷ x) ▷ x) ▷ x)) (by decide)
theorem model35_sat_Eq46 : @Eq46 (Fin 9) model35Magma := by
  letI : Magma (Fin 9) := model35Magma
  exact checkAll1_sound (fun x => x = (x ▷ (x ▷ (x ▷ x)))) (by decide)
theorem model35_sat_Eq48 : @Eq48 (Fin 9) model35Magma := by
  letI : Magma (Fin 9) := model35Magma
  exact checkAll2_sound (fun x y => x = (x ▷ (x ▷ (y ▷ x)))) (by decide)

end

end SelfDistributive.Models
