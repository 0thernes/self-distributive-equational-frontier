module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core

/-!
# All 410 Canonical Chiral Order-<=3 Magma Equations (`SelfDistributive.Equations`)

Literal textbook universal definitions `Eq0` through `Eq409` for every canonical
chiral binary magma identity of order `<= 3` (no op-reversal symmetry, as left
self-distributivity breaks left-right chirality), plus universal (`Implies`) and
finite-shelf (`FinImplies`) implication predicates and zero-axiom congruence helpers.
-/

namespace SelfDistributive.Equations

open SelfDistributive

@[expose] public section

/-- Left congruence helper (0 axioms). -/
theorem congrL {α : Type} [Magma α] {a a' : α} (b : α) (h : a = a') : a ▷ b = a' ▷ b :=
  congrArg (· ▷ b) h

/-- Right congruence helper (0 axioms). -/
theorem congrR {α : Type} [Magma α] (a : α) {b b' : α} (h : b = b') : a ▷ b = a ▷ b' :=
  congrArg (a ▷ ·) h

/-- General (arbitrary finite or infinite) left self-distributive implication. -/
abbrev Implies (P Q : (α : Type) → [Magma α] → Prop) : Prop :=
  ∀ (α : Type) [Magma α], IsShelf α → P α → Q α

/-- Finite-shelf left self-distributive implication (`Fin n`). -/
abbrev FinImplies (P Q : (α : Type) → [Magma α] → Prop) : Prop :=
  ∀ (n : Nat) [Magma (Fin n)], IsShelf (Fin n) → P (Fin n) → Q (Fin n)

/-- Every general shelf implication restricts to all finite shelves. -/
theorem Implies.toFin {P Q : (α : Type) → [Magma α] → Prop} (h : Implies P Q) : FinImplies P Q :=
  fun n _ hLD hP => h (Fin n) hLD hP

/-- Transitivity of general shelf implications. -/
theorem Implies.trans {P Q R : (α : Type) → [Magma α] → Prop}
    (h1 : Implies P Q) (h2 : Implies Q R) : Implies P R :=
  fun α _ hLD hP => h2 α hLD (h1 α hLD hP)

/-- Transitivity of finite-shelf implications. -/
theorem FinImplies.trans {P Q R : (α : Type) → [Magma α] → Prop}
    (h1 : FinImplies P Q) (h2 : FinImplies Q R) : FinImplies P R :=
  fun n _ hLD hP => h2 n hLD (h1 n hLD hP)

/-- Chiral order-0 equation `E0`: `x = x`. -/
abbrev Eq0 (α : Type) [Magma α] : Prop := ∀ x : α, x = x
/-- Chiral order-0 equation `E1`: `x = y`. -/
abbrev Eq1 (α : Type) [Magma α] : Prop := ∀ x y : α, x = y
/-- Chiral order-1 equation `E2`: `x = (x ▷ x)`. -/
abbrev Eq2 (α : Type) [Magma α] : Prop := ∀ x : α, x = (x ▷ x)
/-- Chiral order-1 equation `E3`: `x = (x ▷ y)`. -/
abbrev Eq3 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ y)
/-- Chiral order-1 equation `E4`: `x = (y ▷ x)`. -/
abbrev Eq4 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ x)
/-- Chiral order-1 equation `E5`: `x = (y ▷ y)`. -/
abbrev Eq5 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ y)
/-- Chiral order-1 equation `E6`: `x = (y ▷ z)`. -/
abbrev Eq6 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ z)
/-- Chiral order-2 equation `E7`: `x = (x ▷ (x ▷ x))`. -/
abbrev Eq7 (α : Type) [Magma α] : Prop := ∀ x : α, x = (x ▷ (x ▷ x))
/-- Chiral order-2 equation `E8`: `x = (x ▷ (x ▷ y))`. -/
abbrev Eq8 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (x ▷ y))
/-- Chiral order-2 equation `E9`: `x = (x ▷ (y ▷ x))`. -/
abbrev Eq9 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (y ▷ x))
/-- Chiral order-2 equation `E10`: `x = (x ▷ (y ▷ y))`. -/
abbrev Eq10 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (y ▷ y))
/-- Chiral order-2 equation `E11`: `x = (x ▷ (y ▷ z))`. -/
abbrev Eq11 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ (y ▷ z))
/-- Chiral order-2 equation `E12`: `x = (y ▷ (x ▷ x))`. -/
abbrev Eq12 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (x ▷ x))
/-- Chiral order-2 equation `E13`: `x = (y ▷ (x ▷ y))`. -/
abbrev Eq13 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (x ▷ y))
/-- Chiral order-2 equation `E14`: `x = (y ▷ (x ▷ z))`. -/
abbrev Eq14 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (x ▷ z))
/-- Chiral order-2 equation `E15`: `x = (y ▷ (y ▷ x))`. -/
abbrev Eq15 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (y ▷ x))
/-- Chiral order-2 equation `E16`: `x = (y ▷ (y ▷ y))`. -/
abbrev Eq16 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (y ▷ y))
/-- Chiral order-2 equation `E17`: `x = (y ▷ (y ▷ z))`. -/
abbrev Eq17 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (y ▷ z))
/-- Chiral order-2 equation `E18`: `x = (y ▷ (z ▷ x))`. -/
abbrev Eq18 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ x))
/-- Chiral order-2 equation `E19`: `x = (y ▷ (z ▷ y))`. -/
abbrev Eq19 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ y))
/-- Chiral order-2 equation `E20`: `x = (y ▷ (z ▷ z))`. -/
abbrev Eq20 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ z))
/-- Chiral order-2 equation `E21`: `x = (y ▷ (z ▷ w))`. -/
abbrev Eq21 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (z ▷ w))
/-- Chiral order-2 equation `E22`: `x = ((x ▷ x) ▷ x)`. -/
abbrev Eq22 (α : Type) [Magma α] : Prop := ∀ x : α, x = ((x ▷ x) ▷ x)
/-- Chiral order-2 equation `E23`: `x = ((x ▷ x) ▷ y)`. -/
abbrev Eq23 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ x) ▷ y)
/-- Chiral order-2 equation `E24`: `x = ((x ▷ y) ▷ x)`. -/
abbrev Eq24 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ y) ▷ x)
/-- Chiral order-2 equation `E25`: `x = ((x ▷ y) ▷ y)`. -/
abbrev Eq25 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ y) ▷ y)
/-- Chiral order-2 equation `E26`: `x = ((x ▷ y) ▷ z)`. -/
abbrev Eq26 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ y) ▷ z)
/-- Chiral order-2 equation `E27`: `x = ((y ▷ x) ▷ x)`. -/
abbrev Eq27 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ x) ▷ x)
/-- Chiral order-2 equation `E28`: `x = ((y ▷ x) ▷ y)`. -/
abbrev Eq28 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ x) ▷ y)
/-- Chiral order-2 equation `E29`: `x = ((y ▷ x) ▷ z)`. -/
abbrev Eq29 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ x) ▷ z)
/-- Chiral order-2 equation `E30`: `x = ((y ▷ y) ▷ x)`. -/
abbrev Eq30 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ y) ▷ x)
/-- Chiral order-2 equation `E31`: `x = ((y ▷ y) ▷ y)`. -/
abbrev Eq31 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ y) ▷ y)
/-- Chiral order-2 equation `E32`: `x = ((y ▷ y) ▷ z)`. -/
abbrev Eq32 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ y) ▷ z)
/-- Chiral order-2 equation `E33`: `x = ((y ▷ z) ▷ x)`. -/
abbrev Eq33 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ x)
/-- Chiral order-2 equation `E34`: `x = ((y ▷ z) ▷ y)`. -/
abbrev Eq34 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ y)
/-- Chiral order-2 equation `E35`: `x = ((y ▷ z) ▷ z)`. -/
abbrev Eq35 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ z)
/-- Chiral order-2 equation `E36`: `x = ((y ▷ z) ▷ w)`. -/
abbrev Eq36 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ z) ▷ w)
/-- Chiral order-2 equation `E37`: `(x ▷ x) = (x ▷ y)`. -/
abbrev Eq37 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (x ▷ y)
/-- Chiral order-2 equation `E38`: `(x ▷ x) = (y ▷ x)`. -/
abbrev Eq38 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (y ▷ x)
/-- Chiral order-2 equation `E39`: `(x ▷ x) = (y ▷ y)`. -/
abbrev Eq39 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (y ▷ y)
/-- Chiral order-2 equation `E40`: `(x ▷ x) = (y ▷ z)`. -/
abbrev Eq40 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = (y ▷ z)
/-- Chiral order-2 equation `E41`: `(x ▷ y) = (x ▷ z)`. -/
abbrev Eq41 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (x ▷ z)
/-- Chiral order-2 equation `E42`: `(x ▷ y) = (y ▷ x)`. -/
abbrev Eq42 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (y ▷ x)
/-- Chiral order-2 equation `E43`: `(x ▷ y) = (y ▷ z)`. -/
abbrev Eq43 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (y ▷ z)
/-- Chiral order-2 equation `E44`: `(x ▷ y) = (z ▷ y)`. -/
abbrev Eq44 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ y)
/-- Chiral order-2 equation `E45`: `(x ▷ y) = (z ▷ w)`. -/
abbrev Eq45 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (z ▷ w)
/-- Chiral order-3 equation `E46`: `x = (x ▷ (x ▷ (x ▷ x)))`. -/
abbrev Eq46 (α : Type) [Magma α] : Prop := ∀ x : α, x = (x ▷ (x ▷ (x ▷ x)))
/-- Chiral order-3 equation `E47`: `x = (x ▷ (x ▷ (x ▷ y)))`. -/
abbrev Eq47 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (x ▷ (x ▷ y)))
/-- Chiral order-3 equation `E48`: `x = (x ▷ (x ▷ (y ▷ x)))`. -/
abbrev Eq48 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (x ▷ (y ▷ x)))
/-- Chiral order-3 equation `E49`: `x = (x ▷ (x ▷ (y ▷ y)))`. -/
abbrev Eq49 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (x ▷ (y ▷ y)))
/-- Chiral order-3 equation `E50`: `x = (x ▷ (x ▷ (y ▷ z)))`. -/
abbrev Eq50 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ (x ▷ (y ▷ z)))
/-- Chiral order-3 equation `E51`: `x = (x ▷ (y ▷ (x ▷ x)))`. -/
abbrev Eq51 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (y ▷ (x ▷ x)))
/-- Chiral order-3 equation `E52`: `x = (x ▷ (y ▷ (x ▷ y)))`. -/
abbrev Eq52 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (y ▷ (x ▷ y)))
/-- Chiral order-3 equation `E53`: `x = (x ▷ (y ▷ (x ▷ z)))`. -/
abbrev Eq53 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ (y ▷ (x ▷ z)))
/-- Chiral order-3 equation `E54`: `x = (x ▷ (y ▷ (y ▷ x)))`. -/
abbrev Eq54 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (y ▷ (y ▷ x)))
/-- Chiral order-3 equation `E55`: `x = (x ▷ (y ▷ (y ▷ y)))`. -/
abbrev Eq55 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ (y ▷ (y ▷ y)))
/-- Chiral order-3 equation `E56`: `x = (x ▷ (y ▷ (y ▷ z)))`. -/
abbrev Eq56 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ (y ▷ (y ▷ z)))
/-- Chiral order-3 equation `E57`: `x = (x ▷ (y ▷ (z ▷ x)))`. -/
abbrev Eq57 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ (y ▷ (z ▷ x)))
/-- Chiral order-3 equation `E58`: `x = (x ▷ (y ▷ (z ▷ y)))`. -/
abbrev Eq58 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ (y ▷ (z ▷ y)))
/-- Chiral order-3 equation `E59`: `x = (x ▷ (y ▷ (z ▷ z)))`. -/
abbrev Eq59 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ (y ▷ (z ▷ z)))
/-- Chiral order-3 equation `E60`: `x = (x ▷ (y ▷ (z ▷ w)))`. -/
abbrev Eq60 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (x ▷ (y ▷ (z ▷ w)))
/-- Chiral order-3 equation `E61`: `x = (y ▷ (x ▷ (x ▷ x)))`. -/
abbrev Eq61 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (x ▷ (x ▷ x)))
/-- Chiral order-3 equation `E62`: `x = (y ▷ (x ▷ (x ▷ y)))`. -/
abbrev Eq62 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (x ▷ (x ▷ y)))
/-- Chiral order-3 equation `E63`: `x = (y ▷ (x ▷ (x ▷ z)))`. -/
abbrev Eq63 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (x ▷ (x ▷ z)))
/-- Chiral order-3 equation `E64`: `x = (y ▷ (x ▷ (y ▷ x)))`. -/
abbrev Eq64 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (x ▷ (y ▷ x)))
/-- Chiral order-3 equation `E65`: `x = (y ▷ (x ▷ (y ▷ y)))`. -/
abbrev Eq65 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (x ▷ (y ▷ y)))
/-- Chiral order-3 equation `E66`: `x = (y ▷ (x ▷ (y ▷ z)))`. -/
abbrev Eq66 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (x ▷ (y ▷ z)))
/-- Chiral order-3 equation `E67`: `x = (y ▷ (x ▷ (z ▷ x)))`. -/
abbrev Eq67 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (x ▷ (z ▷ x)))
/-- Chiral order-3 equation `E68`: `x = (y ▷ (x ▷ (z ▷ y)))`. -/
abbrev Eq68 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (x ▷ (z ▷ y)))
/-- Chiral order-3 equation `E69`: `x = (y ▷ (x ▷ (z ▷ z)))`. -/
abbrev Eq69 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (x ▷ (z ▷ z)))
/-- Chiral order-3 equation `E70`: `x = (y ▷ (x ▷ (z ▷ w)))`. -/
abbrev Eq70 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (x ▷ (z ▷ w)))
/-- Chiral order-3 equation `E71`: `x = (y ▷ (y ▷ (x ▷ x)))`. -/
abbrev Eq71 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (y ▷ (x ▷ x)))
/-- Chiral order-3 equation `E72`: `x = (y ▷ (y ▷ (x ▷ y)))`. -/
abbrev Eq72 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (y ▷ (x ▷ y)))
/-- Chiral order-3 equation `E73`: `x = (y ▷ (y ▷ (x ▷ z)))`. -/
abbrev Eq73 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (y ▷ (x ▷ z)))
/-- Chiral order-3 equation `E74`: `x = (y ▷ (y ▷ (y ▷ x)))`. -/
abbrev Eq74 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (y ▷ (y ▷ x)))
/-- Chiral order-3 equation `E75`: `x = (y ▷ (y ▷ (y ▷ y)))`. -/
abbrev Eq75 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ (y ▷ (y ▷ y)))
/-- Chiral order-3 equation `E76`: `x = (y ▷ (y ▷ (y ▷ z)))`. -/
abbrev Eq76 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (y ▷ (y ▷ z)))
/-- Chiral order-3 equation `E77`: `x = (y ▷ (y ▷ (z ▷ x)))`. -/
abbrev Eq77 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (y ▷ (z ▷ x)))
/-- Chiral order-3 equation `E78`: `x = (y ▷ (y ▷ (z ▷ y)))`. -/
abbrev Eq78 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (y ▷ (z ▷ y)))
/-- Chiral order-3 equation `E79`: `x = (y ▷ (y ▷ (z ▷ z)))`. -/
abbrev Eq79 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (y ▷ (z ▷ z)))
/-- Chiral order-3 equation `E80`: `x = (y ▷ (y ▷ (z ▷ w)))`. -/
abbrev Eq80 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (y ▷ (z ▷ w)))
/-- Chiral order-3 equation `E81`: `x = (y ▷ (z ▷ (x ▷ x)))`. -/
abbrev Eq81 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ x)))
/-- Chiral order-3 equation `E82`: `x = (y ▷ (z ▷ (x ▷ y)))`. -/
abbrev Eq82 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ y)))
/-- Chiral order-3 equation `E83`: `x = (y ▷ (z ▷ (x ▷ z)))`. -/
abbrev Eq83 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ z)))
/-- Chiral order-3 equation `E84`: `x = (y ▷ (z ▷ (x ▷ w)))`. -/
abbrev Eq84 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (z ▷ (x ▷ w)))
/-- Chiral order-3 equation `E85`: `x = (y ▷ (z ▷ (y ▷ x)))`. -/
abbrev Eq85 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (y ▷ x)))
/-- Chiral order-3 equation `E86`: `x = (y ▷ (z ▷ (y ▷ y)))`. -/
abbrev Eq86 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (y ▷ y)))
/-- Chiral order-3 equation `E87`: `x = (y ▷ (z ▷ (y ▷ z)))`. -/
abbrev Eq87 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (y ▷ z)))
/-- Chiral order-3 equation `E88`: `x = (y ▷ (z ▷ (y ▷ w)))`. -/
abbrev Eq88 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (z ▷ (y ▷ w)))
/-- Chiral order-3 equation `E89`: `x = (y ▷ (z ▷ (z ▷ x)))`. -/
abbrev Eq89 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (z ▷ x)))
/-- Chiral order-3 equation `E90`: `x = (y ▷ (z ▷ (z ▷ y)))`. -/
abbrev Eq90 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (z ▷ y)))
/-- Chiral order-3 equation `E91`: `x = (y ▷ (z ▷ (z ▷ z)))`. -/
abbrev Eq91 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ (z ▷ (z ▷ z)))
/-- Chiral order-3 equation `E92`: `x = (y ▷ (z ▷ (z ▷ w)))`. -/
abbrev Eq92 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (z ▷ (z ▷ w)))
/-- Chiral order-3 equation `E93`: `x = (y ▷ (z ▷ (w ▷ x)))`. -/
abbrev Eq93 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ x)))
/-- Chiral order-3 equation `E94`: `x = (y ▷ (z ▷ (w ▷ y)))`. -/
abbrev Eq94 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ y)))
/-- Chiral order-3 equation `E95`: `x = (y ▷ (z ▷ (w ▷ z)))`. -/
abbrev Eq95 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ z)))
/-- Chiral order-3 equation `E96`: `x = (y ▷ (z ▷ (w ▷ w)))`. -/
abbrev Eq96 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ w)))
/-- Chiral order-3 equation `E97`: `x = (y ▷ (z ▷ (w ▷ u)))`. -/
abbrev Eq97 (α : Type) [Magma α] : Prop := ∀ x y z w u : α, x = (y ▷ (z ▷ (w ▷ u)))
/-- Chiral order-3 equation `E98`: `x = (x ▷ ((x ▷ x) ▷ x))`. -/
abbrev Eq98 (α : Type) [Magma α] : Prop := ∀ x : α, x = (x ▷ ((x ▷ x) ▷ x))
/-- Chiral order-3 equation `E99`: `x = (x ▷ ((x ▷ x) ▷ y))`. -/
abbrev Eq99 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ ((x ▷ x) ▷ y))
/-- Chiral order-3 equation `E100`: `x = (x ▷ ((x ▷ y) ▷ x))`. -/
abbrev Eq100 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ ((x ▷ y) ▷ x))
/-- Chiral order-3 equation `E101`: `x = (x ▷ ((x ▷ y) ▷ y))`. -/
abbrev Eq101 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ ((x ▷ y) ▷ y))
/-- Chiral order-3 equation `E102`: `x = (x ▷ ((x ▷ y) ▷ z))`. -/
abbrev Eq102 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ ((x ▷ y) ▷ z))
/-- Chiral order-3 equation `E103`: `x = (x ▷ ((y ▷ x) ▷ x))`. -/
abbrev Eq103 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ x))
/-- Chiral order-3 equation `E104`: `x = (x ▷ ((y ▷ x) ▷ y))`. -/
abbrev Eq104 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ y))
/-- Chiral order-3 equation `E105`: `x = (x ▷ ((y ▷ x) ▷ z))`. -/
abbrev Eq105 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ ((y ▷ x) ▷ z))
/-- Chiral order-3 equation `E106`: `x = (x ▷ ((y ▷ y) ▷ x))`. -/
abbrev Eq106 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ ((y ▷ y) ▷ x))
/-- Chiral order-3 equation `E107`: `x = (x ▷ ((y ▷ y) ▷ y))`. -/
abbrev Eq107 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (x ▷ ((y ▷ y) ▷ y))
/-- Chiral order-3 equation `E108`: `x = (x ▷ ((y ▷ y) ▷ z))`. -/
abbrev Eq108 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ ((y ▷ y) ▷ z))
/-- Chiral order-3 equation `E109`: `x = (x ▷ ((y ▷ z) ▷ x))`. -/
abbrev Eq109 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ ((y ▷ z) ▷ x))
/-- Chiral order-3 equation `E110`: `x = (x ▷ ((y ▷ z) ▷ y))`. -/
abbrev Eq110 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ ((y ▷ z) ▷ y))
/-- Chiral order-3 equation `E111`: `x = (x ▷ ((y ▷ z) ▷ z))`. -/
abbrev Eq111 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (x ▷ ((y ▷ z) ▷ z))
/-- Chiral order-3 equation `E112`: `x = (x ▷ ((y ▷ z) ▷ w))`. -/
abbrev Eq112 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (x ▷ ((y ▷ z) ▷ w))
/-- Chiral order-3 equation `E113`: `x = (y ▷ ((x ▷ x) ▷ x))`. -/
abbrev Eq113 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ ((x ▷ x) ▷ x))
/-- Chiral order-3 equation `E114`: `x = (y ▷ ((x ▷ x) ▷ y))`. -/
abbrev Eq114 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ ((x ▷ x) ▷ y))
/-- Chiral order-3 equation `E115`: `x = (y ▷ ((x ▷ x) ▷ z))`. -/
abbrev Eq115 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((x ▷ x) ▷ z))
/-- Chiral order-3 equation `E116`: `x = (y ▷ ((x ▷ y) ▷ x))`. -/
abbrev Eq116 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ ((x ▷ y) ▷ x))
/-- Chiral order-3 equation `E117`: `x = (y ▷ ((x ▷ y) ▷ y))`. -/
abbrev Eq117 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ ((x ▷ y) ▷ y))
/-- Chiral order-3 equation `E118`: `x = (y ▷ ((x ▷ y) ▷ z))`. -/
abbrev Eq118 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((x ▷ y) ▷ z))
/-- Chiral order-3 equation `E119`: `x = (y ▷ ((x ▷ z) ▷ x))`. -/
abbrev Eq119 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((x ▷ z) ▷ x))
/-- Chiral order-3 equation `E120`: `x = (y ▷ ((x ▷ z) ▷ y))`. -/
abbrev Eq120 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((x ▷ z) ▷ y))
/-- Chiral order-3 equation `E121`: `x = (y ▷ ((x ▷ z) ▷ z))`. -/
abbrev Eq121 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((x ▷ z) ▷ z))
/-- Chiral order-3 equation `E122`: `x = (y ▷ ((x ▷ z) ▷ w))`. -/
abbrev Eq122 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((x ▷ z) ▷ w))
/-- Chiral order-3 equation `E123`: `x = (y ▷ ((y ▷ x) ▷ x))`. -/
abbrev Eq123 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ ((y ▷ x) ▷ x))
/-- Chiral order-3 equation `E124`: `x = (y ▷ ((y ▷ x) ▷ y))`. -/
abbrev Eq124 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ ((y ▷ x) ▷ y))
/-- Chiral order-3 equation `E125`: `x = (y ▷ ((y ▷ x) ▷ z))`. -/
abbrev Eq125 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((y ▷ x) ▷ z))
/-- Chiral order-3 equation `E126`: `x = (y ▷ ((y ▷ y) ▷ x))`. -/
abbrev Eq126 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ ((y ▷ y) ▷ x))
/-- Chiral order-3 equation `E127`: `x = (y ▷ ((y ▷ y) ▷ y))`. -/
abbrev Eq127 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (y ▷ ((y ▷ y) ▷ y))
/-- Chiral order-3 equation `E128`: `x = (y ▷ ((y ▷ y) ▷ z))`. -/
abbrev Eq128 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((y ▷ y) ▷ z))
/-- Chiral order-3 equation `E129`: `x = (y ▷ ((y ▷ z) ▷ x))`. -/
abbrev Eq129 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((y ▷ z) ▷ x))
/-- Chiral order-3 equation `E130`: `x = (y ▷ ((y ▷ z) ▷ y))`. -/
abbrev Eq130 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((y ▷ z) ▷ y))
/-- Chiral order-3 equation `E131`: `x = (y ▷ ((y ▷ z) ▷ z))`. -/
abbrev Eq131 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((y ▷ z) ▷ z))
/-- Chiral order-3 equation `E132`: `x = (y ▷ ((y ▷ z) ▷ w))`. -/
abbrev Eq132 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((y ▷ z) ▷ w))
/-- Chiral order-3 equation `E133`: `x = (y ▷ ((z ▷ x) ▷ x))`. -/
abbrev Eq133 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ x) ▷ x))
/-- Chiral order-3 equation `E134`: `x = (y ▷ ((z ▷ x) ▷ y))`. -/
abbrev Eq134 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ x) ▷ y))
/-- Chiral order-3 equation `E135`: `x = (y ▷ ((z ▷ x) ▷ z))`. -/
abbrev Eq135 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ x) ▷ z))
/-- Chiral order-3 equation `E136`: `x = (y ▷ ((z ▷ x) ▷ w))`. -/
abbrev Eq136 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((z ▷ x) ▷ w))
/-- Chiral order-3 equation `E137`: `x = (y ▷ ((z ▷ y) ▷ x))`. -/
abbrev Eq137 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ y) ▷ x))
/-- Chiral order-3 equation `E138`: `x = (y ▷ ((z ▷ y) ▷ y))`. -/
abbrev Eq138 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ y) ▷ y))
/-- Chiral order-3 equation `E139`: `x = (y ▷ ((z ▷ y) ▷ z))`. -/
abbrev Eq139 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ y) ▷ z))
/-- Chiral order-3 equation `E140`: `x = (y ▷ ((z ▷ y) ▷ w))`. -/
abbrev Eq140 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((z ▷ y) ▷ w))
/-- Chiral order-3 equation `E141`: `x = (y ▷ ((z ▷ z) ▷ x))`. -/
abbrev Eq141 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ z) ▷ x))
/-- Chiral order-3 equation `E142`: `x = (y ▷ ((z ▷ z) ▷ y))`. -/
abbrev Eq142 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ z) ▷ y))
/-- Chiral order-3 equation `E143`: `x = (y ▷ ((z ▷ z) ▷ z))`. -/
abbrev Eq143 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (y ▷ ((z ▷ z) ▷ z))
/-- Chiral order-3 equation `E144`: `x = (y ▷ ((z ▷ z) ▷ w))`. -/
abbrev Eq144 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((z ▷ z) ▷ w))
/-- Chiral order-3 equation `E145`: `x = (y ▷ ((z ▷ w) ▷ x))`. -/
abbrev Eq145 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((z ▷ w) ▷ x))
/-- Chiral order-3 equation `E146`: `x = (y ▷ ((z ▷ w) ▷ y))`. -/
abbrev Eq146 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((z ▷ w) ▷ y))
/-- Chiral order-3 equation `E147`: `x = (y ▷ ((z ▷ w) ▷ z))`. -/
abbrev Eq147 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((z ▷ w) ▷ z))
/-- Chiral order-3 equation `E148`: `x = (y ▷ ((z ▷ w) ▷ w))`. -/
abbrev Eq148 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (y ▷ ((z ▷ w) ▷ w))
/-- Chiral order-3 equation `E149`: `x = (y ▷ ((z ▷ w) ▷ u))`. -/
abbrev Eq149 (α : Type) [Magma α] : Prop := ∀ x y z w u : α, x = (y ▷ ((z ▷ w) ▷ u))
/-- Chiral order-3 equation `E150`: `x = ((x ▷ x) ▷ (x ▷ x))`. -/
abbrev Eq150 (α : Type) [Magma α] : Prop := ∀ x : α, x = ((x ▷ x) ▷ (x ▷ x))
/-- Chiral order-3 equation `E151`: `x = ((x ▷ x) ▷ (x ▷ y))`. -/
abbrev Eq151 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ x) ▷ (x ▷ y))
/-- Chiral order-3 equation `E152`: `x = ((x ▷ x) ▷ (y ▷ x))`. -/
abbrev Eq152 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ x) ▷ (y ▷ x))
/-- Chiral order-3 equation `E153`: `x = ((x ▷ x) ▷ (y ▷ y))`. -/
abbrev Eq153 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ x) ▷ (y ▷ y))
/-- Chiral order-3 equation `E154`: `x = ((x ▷ x) ▷ (y ▷ z))`. -/
abbrev Eq154 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ x) ▷ (y ▷ z))
/-- Chiral order-3 equation `E155`: `x = ((x ▷ y) ▷ (x ▷ x))`. -/
abbrev Eq155 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ x))
/-- Chiral order-3 equation `E156`: `x = ((x ▷ y) ▷ (x ▷ y))`. -/
abbrev Eq156 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ y))
/-- Chiral order-3 equation `E157`: `x = ((x ▷ y) ▷ (x ▷ z))`. -/
abbrev Eq157 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ y) ▷ (x ▷ z))
/-- Chiral order-3 equation `E158`: `x = ((x ▷ y) ▷ (y ▷ x))`. -/
abbrev Eq158 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ y) ▷ (y ▷ x))
/-- Chiral order-3 equation `E159`: `x = ((x ▷ y) ▷ (y ▷ y))`. -/
abbrev Eq159 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ y) ▷ (y ▷ y))
/-- Chiral order-3 equation `E160`: `x = ((x ▷ y) ▷ (y ▷ z))`. -/
abbrev Eq160 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ y) ▷ (y ▷ z))
/-- Chiral order-3 equation `E161`: `x = ((x ▷ y) ▷ (z ▷ x))`. -/
abbrev Eq161 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ y) ▷ (z ▷ x))
/-- Chiral order-3 equation `E162`: `x = ((x ▷ y) ▷ (z ▷ y))`. -/
abbrev Eq162 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ y) ▷ (z ▷ y))
/-- Chiral order-3 equation `E163`: `x = ((x ▷ y) ▷ (z ▷ z))`. -/
abbrev Eq163 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ y) ▷ (z ▷ z))
/-- Chiral order-3 equation `E164`: `x = ((x ▷ y) ▷ (z ▷ w))`. -/
abbrev Eq164 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((x ▷ y) ▷ (z ▷ w))
/-- Chiral order-3 equation `E165`: `x = ((y ▷ x) ▷ (x ▷ x))`. -/
abbrev Eq165 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ x) ▷ (x ▷ x))
/-- Chiral order-3 equation `E166`: `x = ((y ▷ x) ▷ (x ▷ y))`. -/
abbrev Eq166 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ x) ▷ (x ▷ y))
/-- Chiral order-3 equation `E167`: `x = ((y ▷ x) ▷ (x ▷ z))`. -/
abbrev Eq167 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ x) ▷ (x ▷ z))
/-- Chiral order-3 equation `E168`: `x = ((y ▷ x) ▷ (y ▷ x))`. -/
abbrev Eq168 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ x))
/-- Chiral order-3 equation `E169`: `x = ((y ▷ x) ▷ (y ▷ y))`. -/
abbrev Eq169 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ y))
/-- Chiral order-3 equation `E170`: `x = ((y ▷ x) ▷ (y ▷ z))`. -/
abbrev Eq170 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ x) ▷ (y ▷ z))
/-- Chiral order-3 equation `E171`: `x = ((y ▷ x) ▷ (z ▷ x))`. -/
abbrev Eq171 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ x) ▷ (z ▷ x))
/-- Chiral order-3 equation `E172`: `x = ((y ▷ x) ▷ (z ▷ y))`. -/
abbrev Eq172 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ x) ▷ (z ▷ y))
/-- Chiral order-3 equation `E173`: `x = ((y ▷ x) ▷ (z ▷ z))`. -/
abbrev Eq173 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ x) ▷ (z ▷ z))
/-- Chiral order-3 equation `E174`: `x = ((y ▷ x) ▷ (z ▷ w))`. -/
abbrev Eq174 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ x) ▷ (z ▷ w))
/-- Chiral order-3 equation `E175`: `x = ((y ▷ y) ▷ (x ▷ x))`. -/
abbrev Eq175 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ y) ▷ (x ▷ x))
/-- Chiral order-3 equation `E176`: `x = ((y ▷ y) ▷ (x ▷ y))`. -/
abbrev Eq176 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ y) ▷ (x ▷ y))
/-- Chiral order-3 equation `E177`: `x = ((y ▷ y) ▷ (x ▷ z))`. -/
abbrev Eq177 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ y) ▷ (x ▷ z))
/-- Chiral order-3 equation `E178`: `x = ((y ▷ y) ▷ (y ▷ x))`. -/
abbrev Eq178 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ y) ▷ (y ▷ x))
/-- Chiral order-3 equation `E179`: `x = ((y ▷ y) ▷ (y ▷ y))`. -/
abbrev Eq179 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ y) ▷ (y ▷ y))
/-- Chiral order-3 equation `E180`: `x = ((y ▷ y) ▷ (y ▷ z))`. -/
abbrev Eq180 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ y) ▷ (y ▷ z))
/-- Chiral order-3 equation `E181`: `x = ((y ▷ y) ▷ (z ▷ x))`. -/
abbrev Eq181 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ y) ▷ (z ▷ x))
/-- Chiral order-3 equation `E182`: `x = ((y ▷ y) ▷ (z ▷ y))`. -/
abbrev Eq182 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ y) ▷ (z ▷ y))
/-- Chiral order-3 equation `E183`: `x = ((y ▷ y) ▷ (z ▷ z))`. -/
abbrev Eq183 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ y) ▷ (z ▷ z))
/-- Chiral order-3 equation `E184`: `x = ((y ▷ y) ▷ (z ▷ w))`. -/
abbrev Eq184 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ y) ▷ (z ▷ w))
/-- Chiral order-3 equation `E185`: `x = ((y ▷ z) ▷ (x ▷ x))`. -/
abbrev Eq185 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (x ▷ x))
/-- Chiral order-3 equation `E186`: `x = ((y ▷ z) ▷ (x ▷ y))`. -/
abbrev Eq186 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (x ▷ y))
/-- Chiral order-3 equation `E187`: `x = ((y ▷ z) ▷ (x ▷ z))`. -/
abbrev Eq187 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (x ▷ z))
/-- Chiral order-3 equation `E188`: `x = ((y ▷ z) ▷ (x ▷ w))`. -/
abbrev Eq188 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ z) ▷ (x ▷ w))
/-- Chiral order-3 equation `E189`: `x = ((y ▷ z) ▷ (y ▷ x))`. -/
abbrev Eq189 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (y ▷ x))
/-- Chiral order-3 equation `E190`: `x = ((y ▷ z) ▷ (y ▷ y))`. -/
abbrev Eq190 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (y ▷ y))
/-- Chiral order-3 equation `E191`: `x = ((y ▷ z) ▷ (y ▷ z))`. -/
abbrev Eq191 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (y ▷ z))
/-- Chiral order-3 equation `E192`: `x = ((y ▷ z) ▷ (y ▷ w))`. -/
abbrev Eq192 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ z) ▷ (y ▷ w))
/-- Chiral order-3 equation `E193`: `x = ((y ▷ z) ▷ (z ▷ x))`. -/
abbrev Eq193 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (z ▷ x))
/-- Chiral order-3 equation `E194`: `x = ((y ▷ z) ▷ (z ▷ y))`. -/
abbrev Eq194 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (z ▷ y))
/-- Chiral order-3 equation `E195`: `x = ((y ▷ z) ▷ (z ▷ z))`. -/
abbrev Eq195 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ z) ▷ (z ▷ z))
/-- Chiral order-3 equation `E196`: `x = ((y ▷ z) ▷ (z ▷ w))`. -/
abbrev Eq196 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ z) ▷ (z ▷ w))
/-- Chiral order-3 equation `E197`: `x = ((y ▷ z) ▷ (w ▷ x))`. -/
abbrev Eq197 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ z) ▷ (w ▷ x))
/-- Chiral order-3 equation `E198`: `x = ((y ▷ z) ▷ (w ▷ y))`. -/
abbrev Eq198 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ z) ▷ (w ▷ y))
/-- Chiral order-3 equation `E199`: `x = ((y ▷ z) ▷ (w ▷ z))`. -/
abbrev Eq199 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ z) ▷ (w ▷ z))
/-- Chiral order-3 equation `E200`: `x = ((y ▷ z) ▷ (w ▷ w))`. -/
abbrev Eq200 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ z) ▷ (w ▷ w))
/-- Chiral order-3 equation `E201`: `x = ((y ▷ z) ▷ (w ▷ u))`. -/
abbrev Eq201 (α : Type) [Magma α] : Prop := ∀ x y z w u : α, x = ((y ▷ z) ▷ (w ▷ u))
/-- Chiral order-3 equation `E202`: `x = ((x ▷ (x ▷ x)) ▷ x)`. -/
abbrev Eq202 (α : Type) [Magma α] : Prop := ∀ x : α, x = ((x ▷ (x ▷ x)) ▷ x)
/-- Chiral order-3 equation `E203`: `x = ((x ▷ (x ▷ x)) ▷ y)`. -/
abbrev Eq203 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ (x ▷ x)) ▷ y)
/-- Chiral order-3 equation `E204`: `x = ((x ▷ (x ▷ y)) ▷ x)`. -/
abbrev Eq204 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ x)
/-- Chiral order-3 equation `E205`: `x = ((x ▷ (x ▷ y)) ▷ y)`. -/
abbrev Eq205 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ y)
/-- Chiral order-3 equation `E206`: `x = ((x ▷ (x ▷ y)) ▷ z)`. -/
abbrev Eq206 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ (x ▷ y)) ▷ z)
/-- Chiral order-3 equation `E207`: `x = ((x ▷ (y ▷ x)) ▷ x)`. -/
abbrev Eq207 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ x)
/-- Chiral order-3 equation `E208`: `x = ((x ▷ (y ▷ x)) ▷ y)`. -/
abbrev Eq208 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ y)
/-- Chiral order-3 equation `E209`: `x = ((x ▷ (y ▷ x)) ▷ z)`. -/
abbrev Eq209 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ (y ▷ x)) ▷ z)
/-- Chiral order-3 equation `E210`: `x = ((x ▷ (y ▷ y)) ▷ x)`. -/
abbrev Eq210 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ (y ▷ y)) ▷ x)
/-- Chiral order-3 equation `E211`: `x = ((x ▷ (y ▷ y)) ▷ y)`. -/
abbrev Eq211 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((x ▷ (y ▷ y)) ▷ y)
/-- Chiral order-3 equation `E212`: `x = ((x ▷ (y ▷ y)) ▷ z)`. -/
abbrev Eq212 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ (y ▷ y)) ▷ z)
/-- Chiral order-3 equation `E213`: `x = ((x ▷ (y ▷ z)) ▷ x)`. -/
abbrev Eq213 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ x)
/-- Chiral order-3 equation `E214`: `x = ((x ▷ (y ▷ z)) ▷ y)`. -/
abbrev Eq214 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ y)
/-- Chiral order-3 equation `E215`: `x = ((x ▷ (y ▷ z)) ▷ z)`. -/
abbrev Eq215 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ z)
/-- Chiral order-3 equation `E216`: `x = ((x ▷ (y ▷ z)) ▷ w)`. -/
abbrev Eq216 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((x ▷ (y ▷ z)) ▷ w)
/-- Chiral order-3 equation `E217`: `x = ((y ▷ (x ▷ x)) ▷ x)`. -/
abbrev Eq217 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ (x ▷ x)) ▷ x)
/-- Chiral order-3 equation `E218`: `x = ((y ▷ (x ▷ x)) ▷ y)`. -/
abbrev Eq218 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ (x ▷ x)) ▷ y)
/-- Chiral order-3 equation `E219`: `x = ((y ▷ (x ▷ x)) ▷ z)`. -/
abbrev Eq219 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (x ▷ x)) ▷ z)
/-- Chiral order-3 equation `E220`: `x = ((y ▷ (x ▷ y)) ▷ x)`. -/
abbrev Eq220 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ x)
/-- Chiral order-3 equation `E221`: `x = ((y ▷ (x ▷ y)) ▷ y)`. -/
abbrev Eq221 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ y)
/-- Chiral order-3 equation `E222`: `x = ((y ▷ (x ▷ y)) ▷ z)`. -/
abbrev Eq222 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (x ▷ y)) ▷ z)
/-- Chiral order-3 equation `E223`: `x = ((y ▷ (x ▷ z)) ▷ x)`. -/
abbrev Eq223 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (x ▷ z)) ▷ x)
/-- Chiral order-3 equation `E224`: `x = ((y ▷ (x ▷ z)) ▷ y)`. -/
abbrev Eq224 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (x ▷ z)) ▷ y)
/-- Chiral order-3 equation `E225`: `x = ((y ▷ (x ▷ z)) ▷ z)`. -/
abbrev Eq225 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (x ▷ z)) ▷ z)
/-- Chiral order-3 equation `E226`: `x = ((y ▷ (x ▷ z)) ▷ w)`. -/
abbrev Eq226 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (x ▷ z)) ▷ w)
/-- Chiral order-3 equation `E227`: `x = ((y ▷ (y ▷ x)) ▷ x)`. -/
abbrev Eq227 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ (y ▷ x)) ▷ x)
/-- Chiral order-3 equation `E228`: `x = ((y ▷ (y ▷ x)) ▷ y)`. -/
abbrev Eq228 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ (y ▷ x)) ▷ y)
/-- Chiral order-3 equation `E229`: `x = ((y ▷ (y ▷ x)) ▷ z)`. -/
abbrev Eq229 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (y ▷ x)) ▷ z)
/-- Chiral order-3 equation `E230`: `x = ((y ▷ (y ▷ y)) ▷ x)`. -/
abbrev Eq230 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ (y ▷ y)) ▷ x)
/-- Chiral order-3 equation `E231`: `x = ((y ▷ (y ▷ y)) ▷ y)`. -/
abbrev Eq231 (α : Type) [Magma α] : Prop := ∀ x y : α, x = ((y ▷ (y ▷ y)) ▷ y)
/-- Chiral order-3 equation `E232`: `x = ((y ▷ (y ▷ y)) ▷ z)`. -/
abbrev Eq232 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (y ▷ y)) ▷ z)
/-- Chiral order-3 equation `E233`: `x = ((y ▷ (y ▷ z)) ▷ x)`. -/
abbrev Eq233 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (y ▷ z)) ▷ x)
/-- Chiral order-3 equation `E234`: `x = ((y ▷ (y ▷ z)) ▷ y)`. -/
abbrev Eq234 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (y ▷ z)) ▷ y)
/-- Chiral order-3 equation `E235`: `x = ((y ▷ (y ▷ z)) ▷ z)`. -/
abbrev Eq235 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (y ▷ z)) ▷ z)
/-- Chiral order-3 equation `E236`: `x = ((y ▷ (y ▷ z)) ▷ w)`. -/
abbrev Eq236 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (y ▷ z)) ▷ w)
/-- Chiral order-3 equation `E237`: `x = ((y ▷ (z ▷ x)) ▷ x)`. -/
abbrev Eq237 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ x)) ▷ x)
/-- Chiral order-3 equation `E238`: `x = ((y ▷ (z ▷ x)) ▷ y)`. -/
abbrev Eq238 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ x)) ▷ y)
/-- Chiral order-3 equation `E239`: `x = ((y ▷ (z ▷ x)) ▷ z)`. -/
abbrev Eq239 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ x)) ▷ z)
/-- Chiral order-3 equation `E240`: `x = ((y ▷ (z ▷ x)) ▷ w)`. -/
abbrev Eq240 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (z ▷ x)) ▷ w)
/-- Chiral order-3 equation `E241`: `x = ((y ▷ (z ▷ y)) ▷ x)`. -/
abbrev Eq241 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ y)) ▷ x)
/-- Chiral order-3 equation `E242`: `x = ((y ▷ (z ▷ y)) ▷ y)`. -/
abbrev Eq242 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ y)) ▷ y)
/-- Chiral order-3 equation `E243`: `x = ((y ▷ (z ▷ y)) ▷ z)`. -/
abbrev Eq243 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ y)) ▷ z)
/-- Chiral order-3 equation `E244`: `x = ((y ▷ (z ▷ y)) ▷ w)`. -/
abbrev Eq244 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (z ▷ y)) ▷ w)
/-- Chiral order-3 equation `E245`: `x = ((y ▷ (z ▷ z)) ▷ x)`. -/
abbrev Eq245 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ x)
/-- Chiral order-3 equation `E246`: `x = ((y ▷ (z ▷ z)) ▷ y)`. -/
abbrev Eq246 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ y)
/-- Chiral order-3 equation `E247`: `x = ((y ▷ (z ▷ z)) ▷ z)`. -/
abbrev Eq247 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ z)
/-- Chiral order-3 equation `E248`: `x = ((y ▷ (z ▷ z)) ▷ w)`. -/
abbrev Eq248 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (z ▷ z)) ▷ w)
/-- Chiral order-3 equation `E249`: `x = ((y ▷ (z ▷ w)) ▷ x)`. -/
abbrev Eq249 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (z ▷ w)) ▷ x)
/-- Chiral order-3 equation `E250`: `x = ((y ▷ (z ▷ w)) ▷ y)`. -/
abbrev Eq250 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (z ▷ w)) ▷ y)
/-- Chiral order-3 equation `E251`: `x = ((y ▷ (z ▷ w)) ▷ z)`. -/
abbrev Eq251 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (z ▷ w)) ▷ z)
/-- Chiral order-3 equation `E252`: `x = ((y ▷ (z ▷ w)) ▷ w)`. -/
abbrev Eq252 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = ((y ▷ (z ▷ w)) ▷ w)
/-- Chiral order-3 equation `E253`: `x = ((y ▷ (z ▷ w)) ▷ u)`. -/
abbrev Eq253 (α : Type) [Magma α] : Prop := ∀ x y z w u : α, x = ((y ▷ (z ▷ w)) ▷ u)
/-- Chiral order-3 equation `E254`: `x = (((x ▷ x) ▷ x) ▷ x)`. -/
abbrev Eq254 (α : Type) [Magma α] : Prop := ∀ x : α, x = (((x ▷ x) ▷ x) ▷ x)
/-- Chiral order-3 equation `E255`: `x = (((x ▷ x) ▷ x) ▷ y)`. -/
abbrev Eq255 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((x ▷ x) ▷ x) ▷ y)
/-- Chiral order-3 equation `E256`: `x = (((x ▷ x) ▷ y) ▷ x)`. -/
abbrev Eq256 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((x ▷ x) ▷ y) ▷ x)
/-- Chiral order-3 equation `E257`: `x = (((x ▷ x) ▷ y) ▷ y)`. -/
abbrev Eq257 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((x ▷ x) ▷ y) ▷ y)
/-- Chiral order-3 equation `E258`: `x = (((x ▷ x) ▷ y) ▷ z)`. -/
abbrev Eq258 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((x ▷ x) ▷ y) ▷ z)
/-- Chiral order-3 equation `E259`: `x = (((x ▷ y) ▷ x) ▷ x)`. -/
abbrev Eq259 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((x ▷ y) ▷ x) ▷ x)
/-- Chiral order-3 equation `E260`: `x = (((x ▷ y) ▷ x) ▷ y)`. -/
abbrev Eq260 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((x ▷ y) ▷ x) ▷ y)
/-- Chiral order-3 equation `E261`: `x = (((x ▷ y) ▷ x) ▷ z)`. -/
abbrev Eq261 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((x ▷ y) ▷ x) ▷ z)
/-- Chiral order-3 equation `E262`: `x = (((x ▷ y) ▷ y) ▷ x)`. -/
abbrev Eq262 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((x ▷ y) ▷ y) ▷ x)
/-- Chiral order-3 equation `E263`: `x = (((x ▷ y) ▷ y) ▷ y)`. -/
abbrev Eq263 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((x ▷ y) ▷ y) ▷ y)
/-- Chiral order-3 equation `E264`: `x = (((x ▷ y) ▷ y) ▷ z)`. -/
abbrev Eq264 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((x ▷ y) ▷ y) ▷ z)
/-- Chiral order-3 equation `E265`: `x = (((x ▷ y) ▷ z) ▷ x)`. -/
abbrev Eq265 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((x ▷ y) ▷ z) ▷ x)
/-- Chiral order-3 equation `E266`: `x = (((x ▷ y) ▷ z) ▷ y)`. -/
abbrev Eq266 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((x ▷ y) ▷ z) ▷ y)
/-- Chiral order-3 equation `E267`: `x = (((x ▷ y) ▷ z) ▷ z)`. -/
abbrev Eq267 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((x ▷ y) ▷ z) ▷ z)
/-- Chiral order-3 equation `E268`: `x = (((x ▷ y) ▷ z) ▷ w)`. -/
abbrev Eq268 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((x ▷ y) ▷ z) ▷ w)
/-- Chiral order-3 equation `E269`: `x = (((y ▷ x) ▷ x) ▷ x)`. -/
abbrev Eq269 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((y ▷ x) ▷ x) ▷ x)
/-- Chiral order-3 equation `E270`: `x = (((y ▷ x) ▷ x) ▷ y)`. -/
abbrev Eq270 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((y ▷ x) ▷ x) ▷ y)
/-- Chiral order-3 equation `E271`: `x = (((y ▷ x) ▷ x) ▷ z)`. -/
abbrev Eq271 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ x) ▷ x) ▷ z)
/-- Chiral order-3 equation `E272`: `x = (((y ▷ x) ▷ y) ▷ x)`. -/
abbrev Eq272 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((y ▷ x) ▷ y) ▷ x)
/-- Chiral order-3 equation `E273`: `x = (((y ▷ x) ▷ y) ▷ y)`. -/
abbrev Eq273 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((y ▷ x) ▷ y) ▷ y)
/-- Chiral order-3 equation `E274`: `x = (((y ▷ x) ▷ y) ▷ z)`. -/
abbrev Eq274 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ x) ▷ y) ▷ z)
/-- Chiral order-3 equation `E275`: `x = (((y ▷ x) ▷ z) ▷ x)`. -/
abbrev Eq275 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ x) ▷ z) ▷ x)
/-- Chiral order-3 equation `E276`: `x = (((y ▷ x) ▷ z) ▷ y)`. -/
abbrev Eq276 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ x) ▷ z) ▷ y)
/-- Chiral order-3 equation `E277`: `x = (((y ▷ x) ▷ z) ▷ z)`. -/
abbrev Eq277 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ x) ▷ z) ▷ z)
/-- Chiral order-3 equation `E278`: `x = (((y ▷ x) ▷ z) ▷ w)`. -/
abbrev Eq278 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ x) ▷ z) ▷ w)
/-- Chiral order-3 equation `E279`: `x = (((y ▷ y) ▷ x) ▷ x)`. -/
abbrev Eq279 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((y ▷ y) ▷ x) ▷ x)
/-- Chiral order-3 equation `E280`: `x = (((y ▷ y) ▷ x) ▷ y)`. -/
abbrev Eq280 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((y ▷ y) ▷ x) ▷ y)
/-- Chiral order-3 equation `E281`: `x = (((y ▷ y) ▷ x) ▷ z)`. -/
abbrev Eq281 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ y) ▷ x) ▷ z)
/-- Chiral order-3 equation `E282`: `x = (((y ▷ y) ▷ y) ▷ x)`. -/
abbrev Eq282 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((y ▷ y) ▷ y) ▷ x)
/-- Chiral order-3 equation `E283`: `x = (((y ▷ y) ▷ y) ▷ y)`. -/
abbrev Eq283 (α : Type) [Magma α] : Prop := ∀ x y : α, x = (((y ▷ y) ▷ y) ▷ y)
/-- Chiral order-3 equation `E284`: `x = (((y ▷ y) ▷ y) ▷ z)`. -/
abbrev Eq284 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ y) ▷ y) ▷ z)
/-- Chiral order-3 equation `E285`: `x = (((y ▷ y) ▷ z) ▷ x)`. -/
abbrev Eq285 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ y) ▷ z) ▷ x)
/-- Chiral order-3 equation `E286`: `x = (((y ▷ y) ▷ z) ▷ y)`. -/
abbrev Eq286 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ y) ▷ z) ▷ y)
/-- Chiral order-3 equation `E287`: `x = (((y ▷ y) ▷ z) ▷ z)`. -/
abbrev Eq287 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ y) ▷ z) ▷ z)
/-- Chiral order-3 equation `E288`: `x = (((y ▷ y) ▷ z) ▷ w)`. -/
abbrev Eq288 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ y) ▷ z) ▷ w)
/-- Chiral order-3 equation `E289`: `x = (((y ▷ z) ▷ x) ▷ x)`. -/
abbrev Eq289 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ x) ▷ x)
/-- Chiral order-3 equation `E290`: `x = (((y ▷ z) ▷ x) ▷ y)`. -/
abbrev Eq290 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ x) ▷ y)
/-- Chiral order-3 equation `E291`: `x = (((y ▷ z) ▷ x) ▷ z)`. -/
abbrev Eq291 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ x) ▷ z)
/-- Chiral order-3 equation `E292`: `x = (((y ▷ z) ▷ x) ▷ w)`. -/
abbrev Eq292 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ z) ▷ x) ▷ w)
/-- Chiral order-3 equation `E293`: `x = (((y ▷ z) ▷ y) ▷ x)`. -/
abbrev Eq293 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ y) ▷ x)
/-- Chiral order-3 equation `E294`: `x = (((y ▷ z) ▷ y) ▷ y)`. -/
abbrev Eq294 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ y) ▷ y)
/-- Chiral order-3 equation `E295`: `x = (((y ▷ z) ▷ y) ▷ z)`. -/
abbrev Eq295 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ y) ▷ z)
/-- Chiral order-3 equation `E296`: `x = (((y ▷ z) ▷ y) ▷ w)`. -/
abbrev Eq296 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ z) ▷ y) ▷ w)
/-- Chiral order-3 equation `E297`: `x = (((y ▷ z) ▷ z) ▷ x)`. -/
abbrev Eq297 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ z) ▷ x)
/-- Chiral order-3 equation `E298`: `x = (((y ▷ z) ▷ z) ▷ y)`. -/
abbrev Eq298 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ z) ▷ y)
/-- Chiral order-3 equation `E299`: `x = (((y ▷ z) ▷ z) ▷ z)`. -/
abbrev Eq299 (α : Type) [Magma α] : Prop := ∀ x y z : α, x = (((y ▷ z) ▷ z) ▷ z)
/-- Chiral order-3 equation `E300`: `x = (((y ▷ z) ▷ z) ▷ w)`. -/
abbrev Eq300 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ z) ▷ z) ▷ w)
/-- Chiral order-3 equation `E301`: `x = (((y ▷ z) ▷ w) ▷ x)`. -/
abbrev Eq301 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ z) ▷ w) ▷ x)
/-- Chiral order-3 equation `E302`: `x = (((y ▷ z) ▷ w) ▷ y)`. -/
abbrev Eq302 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ z) ▷ w) ▷ y)
/-- Chiral order-3 equation `E303`: `x = (((y ▷ z) ▷ w) ▷ z)`. -/
abbrev Eq303 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ z) ▷ w) ▷ z)
/-- Chiral order-3 equation `E304`: `x = (((y ▷ z) ▷ w) ▷ w)`. -/
abbrev Eq304 (α : Type) [Magma α] : Prop := ∀ x y z w : α, x = (((y ▷ z) ▷ w) ▷ w)
/-- Chiral order-3 equation `E305`: `x = (((y ▷ z) ▷ w) ▷ u)`. -/
abbrev Eq305 (α : Type) [Magma α] : Prop := ∀ x y z w u : α, x = (((y ▷ z) ▷ w) ▷ u)
/-- Chiral order-3 equation `E306`: `(x ▷ x) = (x ▷ (x ▷ x))`. -/
abbrev Eq306 (α : Type) [Magma α] : Prop := ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x))
/-- Chiral order-3 equation `E307`: `(x ▷ x) = (x ▷ (x ▷ y))`. -/
abbrev Eq307 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (x ▷ (x ▷ y))
/-- Chiral order-3 equation `E308`: `(x ▷ x) = (x ▷ (y ▷ x))`. -/
abbrev Eq308 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (x ▷ (y ▷ x))
/-- Chiral order-3 equation `E309`: `(x ▷ x) = (x ▷ (y ▷ y))`. -/
abbrev Eq309 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (x ▷ (y ▷ y))
/-- Chiral order-3 equation `E310`: `(x ▷ x) = (x ▷ (y ▷ z))`. -/
abbrev Eq310 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = (x ▷ (y ▷ z))
/-- Chiral order-3 equation `E311`: `(x ▷ x) = (y ▷ (x ▷ x))`. -/
abbrev Eq311 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (y ▷ (x ▷ x))
/-- Chiral order-3 equation `E312`: `(x ▷ x) = (y ▷ (x ▷ y))`. -/
abbrev Eq312 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (y ▷ (x ▷ y))
/-- Chiral order-3 equation `E313`: `(x ▷ x) = (y ▷ (x ▷ z))`. -/
abbrev Eq313 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = (y ▷ (x ▷ z))
/-- Chiral order-3 equation `E314`: `(x ▷ x) = (y ▷ (y ▷ x))`. -/
abbrev Eq314 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (y ▷ (y ▷ x))
/-- Chiral order-3 equation `E315`: `(x ▷ x) = (y ▷ (y ▷ y))`. -/
abbrev Eq315 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = (y ▷ (y ▷ y))
/-- Chiral order-3 equation `E316`: `(x ▷ x) = (y ▷ (y ▷ z))`. -/
abbrev Eq316 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = (y ▷ (y ▷ z))
/-- Chiral order-3 equation `E317`: `(x ▷ x) = (y ▷ (z ▷ x))`. -/
abbrev Eq317 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ x))
/-- Chiral order-3 equation `E318`: `(x ▷ x) = (y ▷ (z ▷ y))`. -/
abbrev Eq318 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ y))
/-- Chiral order-3 equation `E319`: `(x ▷ x) = (y ▷ (z ▷ z))`. -/
abbrev Eq319 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ z))
/-- Chiral order-3 equation `E320`: `(x ▷ x) = (y ▷ (z ▷ w))`. -/
abbrev Eq320 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ x) = (y ▷ (z ▷ w))
/-- Chiral order-3 equation `E321`: `(x ▷ y) = (x ▷ (x ▷ x))`. -/
abbrev Eq321 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ x))
/-- Chiral order-3 equation `E322`: `(x ▷ y) = (x ▷ (x ▷ y))`. -/
abbrev Eq322 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ y))
/-- Chiral order-3 equation `E323`: `(x ▷ y) = (x ▷ (x ▷ z))`. -/
abbrev Eq323 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (x ▷ (x ▷ z))
/-- Chiral order-3 equation `E324`: `(x ▷ y) = (x ▷ (y ▷ x))`. -/
abbrev Eq324 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ x))
/-- Chiral order-3 equation `E325`: `(x ▷ y) = (x ▷ (y ▷ y))`. -/
abbrev Eq325 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y))
/-- Chiral order-3 equation `E326`: `(x ▷ y) = (x ▷ (y ▷ z))`. -/
abbrev Eq326 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (x ▷ (y ▷ z))
/-- Chiral order-3 equation `E327`: `(x ▷ y) = (x ▷ (z ▷ x))`. -/
abbrev Eq327 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (x ▷ (z ▷ x))
/-- Chiral order-3 equation `E328`: `(x ▷ y) = (x ▷ (z ▷ y))`. -/
abbrev Eq328 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (x ▷ (z ▷ y))
/-- Chiral order-3 equation `E329`: `(x ▷ y) = (x ▷ (z ▷ z))`. -/
abbrev Eq329 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (x ▷ (z ▷ z))
/-- Chiral order-3 equation `E330`: `(x ▷ y) = (x ▷ (z ▷ w))`. -/
abbrev Eq330 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (x ▷ (z ▷ w))
/-- Chiral order-3 equation `E331`: `(x ▷ y) = (y ▷ (x ▷ x))`. -/
abbrev Eq331 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (y ▷ (x ▷ x))
/-- Chiral order-3 equation `E332`: `(x ▷ y) = (y ▷ (x ▷ y))`. -/
abbrev Eq332 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (y ▷ (x ▷ y))
/-- Chiral order-3 equation `E333`: `(x ▷ y) = (y ▷ (x ▷ z))`. -/
abbrev Eq333 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (y ▷ (x ▷ z))
/-- Chiral order-3 equation `E334`: `(x ▷ y) = (y ▷ (y ▷ x))`. -/
abbrev Eq334 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (y ▷ (y ▷ x))
/-- Chiral order-3 equation `E335`: `(x ▷ y) = (y ▷ (y ▷ y))`. -/
abbrev Eq335 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = (y ▷ (y ▷ y))
/-- Chiral order-3 equation `E336`: `(x ▷ y) = (y ▷ (y ▷ z))`. -/
abbrev Eq336 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (y ▷ (y ▷ z))
/-- Chiral order-3 equation `E337`: `(x ▷ y) = (y ▷ (z ▷ x))`. -/
abbrev Eq337 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (y ▷ (z ▷ x))
/-- Chiral order-3 equation `E338`: `(x ▷ y) = (y ▷ (z ▷ y))`. -/
abbrev Eq338 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (y ▷ (z ▷ y))
/-- Chiral order-3 equation `E339`: `(x ▷ y) = (y ▷ (z ▷ z))`. -/
abbrev Eq339 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (y ▷ (z ▷ z))
/-- Chiral order-3 equation `E340`: `(x ▷ y) = (y ▷ (z ▷ w))`. -/
abbrev Eq340 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (y ▷ (z ▷ w))
/-- Chiral order-3 equation `E341`: `(x ▷ y) = (z ▷ (x ▷ x))`. -/
abbrev Eq341 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (x ▷ x))
/-- Chiral order-3 equation `E342`: `(x ▷ y) = (z ▷ (x ▷ y))`. -/
abbrev Eq342 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (x ▷ y))
/-- Chiral order-3 equation `E343`: `(x ▷ y) = (z ▷ (x ▷ z))`. -/
abbrev Eq343 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (x ▷ z))
/-- Chiral order-3 equation `E344`: `(x ▷ y) = (z ▷ (x ▷ w))`. -/
abbrev Eq344 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (z ▷ (x ▷ w))
/-- Chiral order-3 equation `E345`: `(x ▷ y) = (z ▷ (y ▷ x))`. -/
abbrev Eq345 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ x))
/-- Chiral order-3 equation `E346`: `(x ▷ y) = (z ▷ (y ▷ y))`. -/
abbrev Eq346 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y))
/-- Chiral order-3 equation `E347`: `(x ▷ y) = (z ▷ (y ▷ z))`. -/
abbrev Eq347 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ z))
/-- Chiral order-3 equation `E348`: `(x ▷ y) = (z ▷ (y ▷ w))`. -/
abbrev Eq348 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (z ▷ (y ▷ w))
/-- Chiral order-3 equation `E349`: `(x ▷ y) = (z ▷ (z ▷ x))`. -/
abbrev Eq349 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (z ▷ x))
/-- Chiral order-3 equation `E350`: `(x ▷ y) = (z ▷ (z ▷ y))`. -/
abbrev Eq350 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (z ▷ y))
/-- Chiral order-3 equation `E351`: `(x ▷ y) = (z ▷ (z ▷ z))`. -/
abbrev Eq351 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = (z ▷ (z ▷ z))
/-- Chiral order-3 equation `E352`: `(x ▷ y) = (z ▷ (z ▷ w))`. -/
abbrev Eq352 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (z ▷ (z ▷ w))
/-- Chiral order-3 equation `E353`: `(x ▷ y) = (z ▷ (w ▷ x))`. -/
abbrev Eq353 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ x))
/-- Chiral order-3 equation `E354`: `(x ▷ y) = (z ▷ (w ▷ y))`. -/
abbrev Eq354 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ y))
/-- Chiral order-3 equation `E355`: `(x ▷ y) = (z ▷ (w ▷ z))`. -/
abbrev Eq355 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ z))
/-- Chiral order-3 equation `E356`: `(x ▷ y) = (z ▷ (w ▷ w))`. -/
abbrev Eq356 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w))
/-- Chiral order-3 equation `E357`: `(x ▷ y) = (z ▷ (w ▷ u))`. -/
abbrev Eq357 (α : Type) [Magma α] : Prop := ∀ x y z w u : α, (x ▷ y) = (z ▷ (w ▷ u))
/-- Chiral order-3 equation `E358`: `(x ▷ x) = ((x ▷ x) ▷ x)`. -/
abbrev Eq358 (α : Type) [Magma α] : Prop := ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x)
/-- Chiral order-3 equation `E359`: `(x ▷ x) = ((x ▷ x) ▷ y)`. -/
abbrev Eq359 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = ((x ▷ x) ▷ y)
/-- Chiral order-3 equation `E360`: `(x ▷ x) = ((x ▷ y) ▷ x)`. -/
abbrev Eq360 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = ((x ▷ y) ▷ x)
/-- Chiral order-3 equation `E361`: `(x ▷ x) = ((x ▷ y) ▷ y)`. -/
abbrev Eq361 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = ((x ▷ y) ▷ y)
/-- Chiral order-3 equation `E362`: `(x ▷ x) = ((x ▷ y) ▷ z)`. -/
abbrev Eq362 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ z)
/-- Chiral order-3 equation `E363`: `(x ▷ x) = ((y ▷ x) ▷ x)`. -/
abbrev Eq363 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = ((y ▷ x) ▷ x)
/-- Chiral order-3 equation `E364`: `(x ▷ x) = ((y ▷ x) ▷ y)`. -/
abbrev Eq364 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = ((y ▷ x) ▷ y)
/-- Chiral order-3 equation `E365`: `(x ▷ x) = ((y ▷ x) ▷ z)`. -/
abbrev Eq365 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = ((y ▷ x) ▷ z)
/-- Chiral order-3 equation `E366`: `(x ▷ x) = ((y ▷ y) ▷ x)`. -/
abbrev Eq366 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = ((y ▷ y) ▷ x)
/-- Chiral order-3 equation `E367`: `(x ▷ x) = ((y ▷ y) ▷ y)`. -/
abbrev Eq367 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ x) = ((y ▷ y) ▷ y)
/-- Chiral order-3 equation `E368`: `(x ▷ x) = ((y ▷ y) ▷ z)`. -/
abbrev Eq368 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = ((y ▷ y) ▷ z)
/-- Chiral order-3 equation `E369`: `(x ▷ x) = ((y ▷ z) ▷ x)`. -/
abbrev Eq369 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = ((y ▷ z) ▷ x)
/-- Chiral order-3 equation `E370`: `(x ▷ x) = ((y ▷ z) ▷ y)`. -/
abbrev Eq370 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = ((y ▷ z) ▷ y)
/-- Chiral order-3 equation `E371`: `(x ▷ x) = ((y ▷ z) ▷ z)`. -/
abbrev Eq371 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ x) = ((y ▷ z) ▷ z)
/-- Chiral order-3 equation `E372`: `(x ▷ x) = ((y ▷ z) ▷ w)`. -/
abbrev Eq372 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ x) = ((y ▷ z) ▷ w)
/-- Chiral order-3 equation `E373`: `(x ▷ y) = ((x ▷ x) ▷ x)`. -/
abbrev Eq373 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ x)
/-- Chiral order-3 equation `E374`: `(x ▷ y) = ((x ▷ x) ▷ y)`. -/
abbrev Eq374 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y)
/-- Chiral order-3 equation `E375`: `(x ▷ y) = ((x ▷ x) ▷ z)`. -/
abbrev Eq375 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((x ▷ x) ▷ z)
/-- Chiral order-3 equation `E376`: `(x ▷ y) = ((x ▷ y) ▷ x)`. -/
abbrev Eq376 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ x)
/-- Chiral order-3 equation `E377`: `(x ▷ y) = ((x ▷ y) ▷ y)`. -/
abbrev Eq377 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y)
/-- Chiral order-3 equation `E378`: `(x ▷ y) = ((x ▷ y) ▷ z)`. -/
abbrev Eq378 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((x ▷ y) ▷ z)
/-- Chiral order-3 equation `E379`: `(x ▷ y) = ((x ▷ z) ▷ x)`. -/
abbrev Eq379 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((x ▷ z) ▷ x)
/-- Chiral order-3 equation `E380`: `(x ▷ y) = ((x ▷ z) ▷ y)`. -/
abbrev Eq380 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((x ▷ z) ▷ y)
/-- Chiral order-3 equation `E381`: `(x ▷ y) = ((x ▷ z) ▷ z)`. -/
abbrev Eq381 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((x ▷ z) ▷ z)
/-- Chiral order-3 equation `E382`: `(x ▷ y) = ((x ▷ z) ▷ w)`. -/
abbrev Eq382 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((x ▷ z) ▷ w)
/-- Chiral order-3 equation `E383`: `(x ▷ y) = ((y ▷ x) ▷ x)`. -/
abbrev Eq383 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = ((y ▷ x) ▷ x)
/-- Chiral order-3 equation `E384`: `(x ▷ y) = ((y ▷ x) ▷ y)`. -/
abbrev Eq384 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = ((y ▷ x) ▷ y)
/-- Chiral order-3 equation `E385`: `(x ▷ y) = ((y ▷ x) ▷ z)`. -/
abbrev Eq385 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((y ▷ x) ▷ z)
/-- Chiral order-3 equation `E386`: `(x ▷ y) = ((y ▷ y) ▷ x)`. -/
abbrev Eq386 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = ((y ▷ y) ▷ x)
/-- Chiral order-3 equation `E387`: `(x ▷ y) = ((y ▷ y) ▷ y)`. -/
abbrev Eq387 (α : Type) [Magma α] : Prop := ∀ x y : α, (x ▷ y) = ((y ▷ y) ▷ y)
/-- Chiral order-3 equation `E388`: `(x ▷ y) = ((y ▷ y) ▷ z)`. -/
abbrev Eq388 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((y ▷ y) ▷ z)
/-- Chiral order-3 equation `E389`: `(x ▷ y) = ((y ▷ z) ▷ x)`. -/
abbrev Eq389 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((y ▷ z) ▷ x)
/-- Chiral order-3 equation `E390`: `(x ▷ y) = ((y ▷ z) ▷ y)`. -/
abbrev Eq390 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((y ▷ z) ▷ y)
/-- Chiral order-3 equation `E391`: `(x ▷ y) = ((y ▷ z) ▷ z)`. -/
abbrev Eq391 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((y ▷ z) ▷ z)
/-- Chiral order-3 equation `E392`: `(x ▷ y) = ((y ▷ z) ▷ w)`. -/
abbrev Eq392 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((y ▷ z) ▷ w)
/-- Chiral order-3 equation `E393`: `(x ▷ y) = ((z ▷ x) ▷ x)`. -/
abbrev Eq393 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ x) ▷ x)
/-- Chiral order-3 equation `E394`: `(x ▷ y) = ((z ▷ x) ▷ y)`. -/
abbrev Eq394 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ x) ▷ y)
/-- Chiral order-3 equation `E395`: `(x ▷ y) = ((z ▷ x) ▷ z)`. -/
abbrev Eq395 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ x) ▷ z)
/-- Chiral order-3 equation `E396`: `(x ▷ y) = ((z ▷ x) ▷ w)`. -/
abbrev Eq396 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((z ▷ x) ▷ w)
/-- Chiral order-3 equation `E397`: `(x ▷ y) = ((z ▷ y) ▷ x)`. -/
abbrev Eq397 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ y) ▷ x)
/-- Chiral order-3 equation `E398`: `(x ▷ y) = ((z ▷ y) ▷ y)`. -/
abbrev Eq398 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ y) ▷ y)
/-- Chiral order-3 equation `E399`: `(x ▷ y) = ((z ▷ y) ▷ z)`. -/
abbrev Eq399 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ y) ▷ z)
/-- Chiral order-3 equation `E400`: `(x ▷ y) = ((z ▷ y) ▷ w)`. -/
abbrev Eq400 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((z ▷ y) ▷ w)
/-- Chiral order-3 equation `E401`: `(x ▷ y) = ((z ▷ z) ▷ x)`. -/
abbrev Eq401 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ z) ▷ x)
/-- Chiral order-3 equation `E402`: `(x ▷ y) = ((z ▷ z) ▷ y)`. -/
abbrev Eq402 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ z) ▷ y)
/-- Chiral order-3 equation `E403`: `(x ▷ y) = ((z ▷ z) ▷ z)`. -/
abbrev Eq403 (α : Type) [Magma α] : Prop := ∀ x y z : α, (x ▷ y) = ((z ▷ z) ▷ z)
/-- Chiral order-3 equation `E404`: `(x ▷ y) = ((z ▷ z) ▷ w)`. -/
abbrev Eq404 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((z ▷ z) ▷ w)
/-- Chiral order-3 equation `E405`: `(x ▷ y) = ((z ▷ w) ▷ x)`. -/
abbrev Eq405 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((z ▷ w) ▷ x)
/-- Chiral order-3 equation `E406`: `(x ▷ y) = ((z ▷ w) ▷ y)`. -/
abbrev Eq406 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((z ▷ w) ▷ y)
/-- Chiral order-3 equation `E407`: `(x ▷ y) = ((z ▷ w) ▷ z)`. -/
abbrev Eq407 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((z ▷ w) ▷ z)
/-- Chiral order-3 equation `E408`: `(x ▷ y) = ((z ▷ w) ▷ w)`. -/
abbrev Eq408 (α : Type) [Magma α] : Prop := ∀ x y z w : α, (x ▷ y) = ((z ▷ w) ▷ w)
/-- Chiral order-3 equation `E409`: `(x ▷ y) = ((z ▷ w) ▷ u)`. -/
abbrev Eq409 (α : Type) [Magma α] : Prop := ∀ x y z w u : α, (x ▷ y) = ((z ▷ w) ▷ u)

/-- Indexed dispatcher `EqAt i` over all `410` canonical chiral equations. -/
def EqAt (i : Fin 410) (α : Type) [Magma α] : Prop :=
  if i.val < 205 then
    if i.val < 102 then
      if i.val < 51 then
        if i.val < 25 then
          if i.val < 12 then
            if i.val < 6 then
              if i.val < 3 then
                if i.val < 1 then
                  Eq0 α
                else
                  if i.val < 2 then
                    Eq1 α
                  else
                    Eq2 α
              else
                if i.val < 4 then
                  Eq3 α
                else
                  if i.val < 5 then
                    Eq4 α
                  else
                    Eq5 α
            else
              if i.val < 9 then
                if i.val < 7 then
                  Eq6 α
                else
                  if i.val < 8 then
                    Eq7 α
                  else
                    Eq8 α
              else
                if i.val < 10 then
                  Eq9 α
                else
                  if i.val < 11 then
                    Eq10 α
                  else
                    Eq11 α
          else
            if i.val < 18 then
              if i.val < 15 then
                if i.val < 13 then
                  Eq12 α
                else
                  if i.val < 14 then
                    Eq13 α
                  else
                    Eq14 α
              else
                if i.val < 16 then
                  Eq15 α
                else
                  if i.val < 17 then
                    Eq16 α
                  else
                    Eq17 α
            else
              if i.val < 21 then
                if i.val < 19 then
                  Eq18 α
                else
                  if i.val < 20 then
                    Eq19 α
                  else
                    Eq20 α
              else
                if i.val < 23 then
                  if i.val < 22 then
                    Eq21 α
                  else
                    Eq22 α
                else
                  if i.val < 24 then
                    Eq23 α
                  else
                    Eq24 α
        else
          if i.val < 38 then
            if i.val < 31 then
              if i.val < 28 then
                if i.val < 26 then
                  Eq25 α
                else
                  if i.val < 27 then
                    Eq26 α
                  else
                    Eq27 α
              else
                if i.val < 29 then
                  Eq28 α
                else
                  if i.val < 30 then
                    Eq29 α
                  else
                    Eq30 α
            else
              if i.val < 34 then
                if i.val < 32 then
                  Eq31 α
                else
                  if i.val < 33 then
                    Eq32 α
                  else
                    Eq33 α
              else
                if i.val < 36 then
                  if i.val < 35 then
                    Eq34 α
                  else
                    Eq35 α
                else
                  if i.val < 37 then
                    Eq36 α
                  else
                    Eq37 α
          else
            if i.val < 44 then
              if i.val < 41 then
                if i.val < 39 then
                  Eq38 α
                else
                  if i.val < 40 then
                    Eq39 α
                  else
                    Eq40 α
              else
                if i.val < 42 then
                  Eq41 α
                else
                  if i.val < 43 then
                    Eq42 α
                  else
                    Eq43 α
            else
              if i.val < 47 then
                if i.val < 45 then
                  Eq44 α
                else
                  if i.val < 46 then
                    Eq45 α
                  else
                    Eq46 α
              else
                if i.val < 49 then
                  if i.val < 48 then
                    Eq47 α
                  else
                    Eq48 α
                else
                  if i.val < 50 then
                    Eq49 α
                  else
                    Eq50 α
      else
        if i.val < 76 then
          if i.val < 63 then
            if i.val < 57 then
              if i.val < 54 then
                if i.val < 52 then
                  Eq51 α
                else
                  if i.val < 53 then
                    Eq52 α
                  else
                    Eq53 α
              else
                if i.val < 55 then
                  Eq54 α
                else
                  if i.val < 56 then
                    Eq55 α
                  else
                    Eq56 α
            else
              if i.val < 60 then
                if i.val < 58 then
                  Eq57 α
                else
                  if i.val < 59 then
                    Eq58 α
                  else
                    Eq59 α
              else
                if i.val < 61 then
                  Eq60 α
                else
                  if i.val < 62 then
                    Eq61 α
                  else
                    Eq62 α
          else
            if i.val < 69 then
              if i.val < 66 then
                if i.val < 64 then
                  Eq63 α
                else
                  if i.val < 65 then
                    Eq64 α
                  else
                    Eq65 α
              else
                if i.val < 67 then
                  Eq66 α
                else
                  if i.val < 68 then
                    Eq67 α
                  else
                    Eq68 α
            else
              if i.val < 72 then
                if i.val < 70 then
                  Eq69 α
                else
                  if i.val < 71 then
                    Eq70 α
                  else
                    Eq71 α
              else
                if i.val < 74 then
                  if i.val < 73 then
                    Eq72 α
                  else
                    Eq73 α
                else
                  if i.val < 75 then
                    Eq74 α
                  else
                    Eq75 α
        else
          if i.val < 89 then
            if i.val < 82 then
              if i.val < 79 then
                if i.val < 77 then
                  Eq76 α
                else
                  if i.val < 78 then
                    Eq77 α
                  else
                    Eq78 α
              else
                if i.val < 80 then
                  Eq79 α
                else
                  if i.val < 81 then
                    Eq80 α
                  else
                    Eq81 α
            else
              if i.val < 85 then
                if i.val < 83 then
                  Eq82 α
                else
                  if i.val < 84 then
                    Eq83 α
                  else
                    Eq84 α
              else
                if i.val < 87 then
                  if i.val < 86 then
                    Eq85 α
                  else
                    Eq86 α
                else
                  if i.val < 88 then
                    Eq87 α
                  else
                    Eq88 α
          else
            if i.val < 95 then
              if i.val < 92 then
                if i.val < 90 then
                  Eq89 α
                else
                  if i.val < 91 then
                    Eq90 α
                  else
                    Eq91 α
              else
                if i.val < 93 then
                  Eq92 α
                else
                  if i.val < 94 then
                    Eq93 α
                  else
                    Eq94 α
            else
              if i.val < 98 then
                if i.val < 96 then
                  Eq95 α
                else
                  if i.val < 97 then
                    Eq96 α
                  else
                    Eq97 α
              else
                if i.val < 100 then
                  if i.val < 99 then
                    Eq98 α
                  else
                    Eq99 α
                else
                  if i.val < 101 then
                    Eq100 α
                  else
                    Eq101 α
    else
      if i.val < 153 then
        if i.val < 127 then
          if i.val < 114 then
            if i.val < 108 then
              if i.val < 105 then
                if i.val < 103 then
                  Eq102 α
                else
                  if i.val < 104 then
                    Eq103 α
                  else
                    Eq104 α
              else
                if i.val < 106 then
                  Eq105 α
                else
                  if i.val < 107 then
                    Eq106 α
                  else
                    Eq107 α
            else
              if i.val < 111 then
                if i.val < 109 then
                  Eq108 α
                else
                  if i.val < 110 then
                    Eq109 α
                  else
                    Eq110 α
              else
                if i.val < 112 then
                  Eq111 α
                else
                  if i.val < 113 then
                    Eq112 α
                  else
                    Eq113 α
          else
            if i.val < 120 then
              if i.val < 117 then
                if i.val < 115 then
                  Eq114 α
                else
                  if i.val < 116 then
                    Eq115 α
                  else
                    Eq116 α
              else
                if i.val < 118 then
                  Eq117 α
                else
                  if i.val < 119 then
                    Eq118 α
                  else
                    Eq119 α
            else
              if i.val < 123 then
                if i.val < 121 then
                  Eq120 α
                else
                  if i.val < 122 then
                    Eq121 α
                  else
                    Eq122 α
              else
                if i.val < 125 then
                  if i.val < 124 then
                    Eq123 α
                  else
                    Eq124 α
                else
                  if i.val < 126 then
                    Eq125 α
                  else
                    Eq126 α
        else
          if i.val < 140 then
            if i.val < 133 then
              if i.val < 130 then
                if i.val < 128 then
                  Eq127 α
                else
                  if i.val < 129 then
                    Eq128 α
                  else
                    Eq129 α
              else
                if i.val < 131 then
                  Eq130 α
                else
                  if i.val < 132 then
                    Eq131 α
                  else
                    Eq132 α
            else
              if i.val < 136 then
                if i.val < 134 then
                  Eq133 α
                else
                  if i.val < 135 then
                    Eq134 α
                  else
                    Eq135 α
              else
                if i.val < 138 then
                  if i.val < 137 then
                    Eq136 α
                  else
                    Eq137 α
                else
                  if i.val < 139 then
                    Eq138 α
                  else
                    Eq139 α
          else
            if i.val < 146 then
              if i.val < 143 then
                if i.val < 141 then
                  Eq140 α
                else
                  if i.val < 142 then
                    Eq141 α
                  else
                    Eq142 α
              else
                if i.val < 144 then
                  Eq143 α
                else
                  if i.val < 145 then
                    Eq144 α
                  else
                    Eq145 α
            else
              if i.val < 149 then
                if i.val < 147 then
                  Eq146 α
                else
                  if i.val < 148 then
                    Eq147 α
                  else
                    Eq148 α
              else
                if i.val < 151 then
                  if i.val < 150 then
                    Eq149 α
                  else
                    Eq150 α
                else
                  if i.val < 152 then
                    Eq151 α
                  else
                    Eq152 α
      else
        if i.val < 179 then
          if i.val < 166 then
            if i.val < 159 then
              if i.val < 156 then
                if i.val < 154 then
                  Eq153 α
                else
                  if i.val < 155 then
                    Eq154 α
                  else
                    Eq155 α
              else
                if i.val < 157 then
                  Eq156 α
                else
                  if i.val < 158 then
                    Eq157 α
                  else
                    Eq158 α
            else
              if i.val < 162 then
                if i.val < 160 then
                  Eq159 α
                else
                  if i.val < 161 then
                    Eq160 α
                  else
                    Eq161 α
              else
                if i.val < 164 then
                  if i.val < 163 then
                    Eq162 α
                  else
                    Eq163 α
                else
                  if i.val < 165 then
                    Eq164 α
                  else
                    Eq165 α
          else
            if i.val < 172 then
              if i.val < 169 then
                if i.val < 167 then
                  Eq166 α
                else
                  if i.val < 168 then
                    Eq167 α
                  else
                    Eq168 α
              else
                if i.val < 170 then
                  Eq169 α
                else
                  if i.val < 171 then
                    Eq170 α
                  else
                    Eq171 α
            else
              if i.val < 175 then
                if i.val < 173 then
                  Eq172 α
                else
                  if i.val < 174 then
                    Eq173 α
                  else
                    Eq174 α
              else
                if i.val < 177 then
                  if i.val < 176 then
                    Eq175 α
                  else
                    Eq176 α
                else
                  if i.val < 178 then
                    Eq177 α
                  else
                    Eq178 α
        else
          if i.val < 192 then
            if i.val < 185 then
              if i.val < 182 then
                if i.val < 180 then
                  Eq179 α
                else
                  if i.val < 181 then
                    Eq180 α
                  else
                    Eq181 α
              else
                if i.val < 183 then
                  Eq182 α
                else
                  if i.val < 184 then
                    Eq183 α
                  else
                    Eq184 α
            else
              if i.val < 188 then
                if i.val < 186 then
                  Eq185 α
                else
                  if i.val < 187 then
                    Eq186 α
                  else
                    Eq187 α
              else
                if i.val < 190 then
                  if i.val < 189 then
                    Eq188 α
                  else
                    Eq189 α
                else
                  if i.val < 191 then
                    Eq190 α
                  else
                    Eq191 α
          else
            if i.val < 198 then
              if i.val < 195 then
                if i.val < 193 then
                  Eq192 α
                else
                  if i.val < 194 then
                    Eq193 α
                  else
                    Eq194 α
              else
                if i.val < 196 then
                  Eq195 α
                else
                  if i.val < 197 then
                    Eq196 α
                  else
                    Eq197 α
            else
              if i.val < 201 then
                if i.val < 199 then
                  Eq198 α
                else
                  if i.val < 200 then
                    Eq199 α
                  else
                    Eq200 α
              else
                if i.val < 203 then
                  if i.val < 202 then
                    Eq201 α
                  else
                    Eq202 α
                else
                  if i.val < 204 then
                    Eq203 α
                  else
                    Eq204 α
  else
    if i.val < 307 then
      if i.val < 256 then
        if i.val < 230 then
          if i.val < 217 then
            if i.val < 211 then
              if i.val < 208 then
                if i.val < 206 then
                  Eq205 α
                else
                  if i.val < 207 then
                    Eq206 α
                  else
                    Eq207 α
              else
                if i.val < 209 then
                  Eq208 α
                else
                  if i.val < 210 then
                    Eq209 α
                  else
                    Eq210 α
            else
              if i.val < 214 then
                if i.val < 212 then
                  Eq211 α
                else
                  if i.val < 213 then
                    Eq212 α
                  else
                    Eq213 α
              else
                if i.val < 215 then
                  Eq214 α
                else
                  if i.val < 216 then
                    Eq215 α
                  else
                    Eq216 α
          else
            if i.val < 223 then
              if i.val < 220 then
                if i.val < 218 then
                  Eq217 α
                else
                  if i.val < 219 then
                    Eq218 α
                  else
                    Eq219 α
              else
                if i.val < 221 then
                  Eq220 α
                else
                  if i.val < 222 then
                    Eq221 α
                  else
                    Eq222 α
            else
              if i.val < 226 then
                if i.val < 224 then
                  Eq223 α
                else
                  if i.val < 225 then
                    Eq224 α
                  else
                    Eq225 α
              else
                if i.val < 228 then
                  if i.val < 227 then
                    Eq226 α
                  else
                    Eq227 α
                else
                  if i.val < 229 then
                    Eq228 α
                  else
                    Eq229 α
        else
          if i.val < 243 then
            if i.val < 236 then
              if i.val < 233 then
                if i.val < 231 then
                  Eq230 α
                else
                  if i.val < 232 then
                    Eq231 α
                  else
                    Eq232 α
              else
                if i.val < 234 then
                  Eq233 α
                else
                  if i.val < 235 then
                    Eq234 α
                  else
                    Eq235 α
            else
              if i.val < 239 then
                if i.val < 237 then
                  Eq236 α
                else
                  if i.val < 238 then
                    Eq237 α
                  else
                    Eq238 α
              else
                if i.val < 241 then
                  if i.val < 240 then
                    Eq239 α
                  else
                    Eq240 α
                else
                  if i.val < 242 then
                    Eq241 α
                  else
                    Eq242 α
          else
            if i.val < 249 then
              if i.val < 246 then
                if i.val < 244 then
                  Eq243 α
                else
                  if i.val < 245 then
                    Eq244 α
                  else
                    Eq245 α
              else
                if i.val < 247 then
                  Eq246 α
                else
                  if i.val < 248 then
                    Eq247 α
                  else
                    Eq248 α
            else
              if i.val < 252 then
                if i.val < 250 then
                  Eq249 α
                else
                  if i.val < 251 then
                    Eq250 α
                  else
                    Eq251 α
              else
                if i.val < 254 then
                  if i.val < 253 then
                    Eq252 α
                  else
                    Eq253 α
                else
                  if i.val < 255 then
                    Eq254 α
                  else
                    Eq255 α
      else
        if i.val < 281 then
          if i.val < 268 then
            if i.val < 262 then
              if i.val < 259 then
                if i.val < 257 then
                  Eq256 α
                else
                  if i.val < 258 then
                    Eq257 α
                  else
                    Eq258 α
              else
                if i.val < 260 then
                  Eq259 α
                else
                  if i.val < 261 then
                    Eq260 α
                  else
                    Eq261 α
            else
              if i.val < 265 then
                if i.val < 263 then
                  Eq262 α
                else
                  if i.val < 264 then
                    Eq263 α
                  else
                    Eq264 α
              else
                if i.val < 266 then
                  Eq265 α
                else
                  if i.val < 267 then
                    Eq266 α
                  else
                    Eq267 α
          else
            if i.val < 274 then
              if i.val < 271 then
                if i.val < 269 then
                  Eq268 α
                else
                  if i.val < 270 then
                    Eq269 α
                  else
                    Eq270 α
              else
                if i.val < 272 then
                  Eq271 α
                else
                  if i.val < 273 then
                    Eq272 α
                  else
                    Eq273 α
            else
              if i.val < 277 then
                if i.val < 275 then
                  Eq274 α
                else
                  if i.val < 276 then
                    Eq275 α
                  else
                    Eq276 α
              else
                if i.val < 279 then
                  if i.val < 278 then
                    Eq277 α
                  else
                    Eq278 α
                else
                  if i.val < 280 then
                    Eq279 α
                  else
                    Eq280 α
        else
          if i.val < 294 then
            if i.val < 287 then
              if i.val < 284 then
                if i.val < 282 then
                  Eq281 α
                else
                  if i.val < 283 then
                    Eq282 α
                  else
                    Eq283 α
              else
                if i.val < 285 then
                  Eq284 α
                else
                  if i.val < 286 then
                    Eq285 α
                  else
                    Eq286 α
            else
              if i.val < 290 then
                if i.val < 288 then
                  Eq287 α
                else
                  if i.val < 289 then
                    Eq288 α
                  else
                    Eq289 α
              else
                if i.val < 292 then
                  if i.val < 291 then
                    Eq290 α
                  else
                    Eq291 α
                else
                  if i.val < 293 then
                    Eq292 α
                  else
                    Eq293 α
          else
            if i.val < 300 then
              if i.val < 297 then
                if i.val < 295 then
                  Eq294 α
                else
                  if i.val < 296 then
                    Eq295 α
                  else
                    Eq296 α
              else
                if i.val < 298 then
                  Eq297 α
                else
                  if i.val < 299 then
                    Eq298 α
                  else
                    Eq299 α
            else
              if i.val < 303 then
                if i.val < 301 then
                  Eq300 α
                else
                  if i.val < 302 then
                    Eq301 α
                  else
                    Eq302 α
              else
                if i.val < 305 then
                  if i.val < 304 then
                    Eq303 α
                  else
                    Eq304 α
                else
                  if i.val < 306 then
                    Eq305 α
                  else
                    Eq306 α
    else
      if i.val < 358 then
        if i.val < 332 then
          if i.val < 319 then
            if i.val < 313 then
              if i.val < 310 then
                if i.val < 308 then
                  Eq307 α
                else
                  if i.val < 309 then
                    Eq308 α
                  else
                    Eq309 α
              else
                if i.val < 311 then
                  Eq310 α
                else
                  if i.val < 312 then
                    Eq311 α
                  else
                    Eq312 α
            else
              if i.val < 316 then
                if i.val < 314 then
                  Eq313 α
                else
                  if i.val < 315 then
                    Eq314 α
                  else
                    Eq315 α
              else
                if i.val < 317 then
                  Eq316 α
                else
                  if i.val < 318 then
                    Eq317 α
                  else
                    Eq318 α
          else
            if i.val < 325 then
              if i.val < 322 then
                if i.val < 320 then
                  Eq319 α
                else
                  if i.val < 321 then
                    Eq320 α
                  else
                    Eq321 α
              else
                if i.val < 323 then
                  Eq322 α
                else
                  if i.val < 324 then
                    Eq323 α
                  else
                    Eq324 α
            else
              if i.val < 328 then
                if i.val < 326 then
                  Eq325 α
                else
                  if i.val < 327 then
                    Eq326 α
                  else
                    Eq327 α
              else
                if i.val < 330 then
                  if i.val < 329 then
                    Eq328 α
                  else
                    Eq329 α
                else
                  if i.val < 331 then
                    Eq330 α
                  else
                    Eq331 α
        else
          if i.val < 345 then
            if i.val < 338 then
              if i.val < 335 then
                if i.val < 333 then
                  Eq332 α
                else
                  if i.val < 334 then
                    Eq333 α
                  else
                    Eq334 α
              else
                if i.val < 336 then
                  Eq335 α
                else
                  if i.val < 337 then
                    Eq336 α
                  else
                    Eq337 α
            else
              if i.val < 341 then
                if i.val < 339 then
                  Eq338 α
                else
                  if i.val < 340 then
                    Eq339 α
                  else
                    Eq340 α
              else
                if i.val < 343 then
                  if i.val < 342 then
                    Eq341 α
                  else
                    Eq342 α
                else
                  if i.val < 344 then
                    Eq343 α
                  else
                    Eq344 α
          else
            if i.val < 351 then
              if i.val < 348 then
                if i.val < 346 then
                  Eq345 α
                else
                  if i.val < 347 then
                    Eq346 α
                  else
                    Eq347 α
              else
                if i.val < 349 then
                  Eq348 α
                else
                  if i.val < 350 then
                    Eq349 α
                  else
                    Eq350 α
            else
              if i.val < 354 then
                if i.val < 352 then
                  Eq351 α
                else
                  if i.val < 353 then
                    Eq352 α
                  else
                    Eq353 α
              else
                if i.val < 356 then
                  if i.val < 355 then
                    Eq354 α
                  else
                    Eq355 α
                else
                  if i.val < 357 then
                    Eq356 α
                  else
                    Eq357 α
      else
        if i.val < 384 then
          if i.val < 371 then
            if i.val < 364 then
              if i.val < 361 then
                if i.val < 359 then
                  Eq358 α
                else
                  if i.val < 360 then
                    Eq359 α
                  else
                    Eq360 α
              else
                if i.val < 362 then
                  Eq361 α
                else
                  if i.val < 363 then
                    Eq362 α
                  else
                    Eq363 α
            else
              if i.val < 367 then
                if i.val < 365 then
                  Eq364 α
                else
                  if i.val < 366 then
                    Eq365 α
                  else
                    Eq366 α
              else
                if i.val < 369 then
                  if i.val < 368 then
                    Eq367 α
                  else
                    Eq368 α
                else
                  if i.val < 370 then
                    Eq369 α
                  else
                    Eq370 α
          else
            if i.val < 377 then
              if i.val < 374 then
                if i.val < 372 then
                  Eq371 α
                else
                  if i.val < 373 then
                    Eq372 α
                  else
                    Eq373 α
              else
                if i.val < 375 then
                  Eq374 α
                else
                  if i.val < 376 then
                    Eq375 α
                  else
                    Eq376 α
            else
              if i.val < 380 then
                if i.val < 378 then
                  Eq377 α
                else
                  if i.val < 379 then
                    Eq378 α
                  else
                    Eq379 α
              else
                if i.val < 382 then
                  if i.val < 381 then
                    Eq380 α
                  else
                    Eq381 α
                else
                  if i.val < 383 then
                    Eq382 α
                  else
                    Eq383 α
        else
          if i.val < 397 then
            if i.val < 390 then
              if i.val < 387 then
                if i.val < 385 then
                  Eq384 α
                else
                  if i.val < 386 then
                    Eq385 α
                  else
                    Eq386 α
              else
                if i.val < 388 then
                  Eq387 α
                else
                  if i.val < 389 then
                    Eq388 α
                  else
                    Eq389 α
            else
              if i.val < 393 then
                if i.val < 391 then
                  Eq390 α
                else
                  if i.val < 392 then
                    Eq391 α
                  else
                    Eq392 α
              else
                if i.val < 395 then
                  if i.val < 394 then
                    Eq393 α
                  else
                    Eq394 α
                else
                  if i.val < 396 then
                    Eq395 α
                  else
                    Eq396 α
          else
            if i.val < 403 then
              if i.val < 400 then
                if i.val < 398 then
                  Eq397 α
                else
                  if i.val < 399 then
                    Eq398 α
                  else
                    Eq399 α
              else
                if i.val < 401 then
                  Eq400 α
                else
                  if i.val < 402 then
                    Eq401 α
                  else
                    Eq402 α
            else
              if i.val < 406 then
                if i.val < 404 then
                  Eq403 α
                else
                  if i.val < 405 then
                    Eq404 α
                  else
                    Eq405 α
              else
                if i.val < 408 then
                  if i.val < 407 then
                    Eq406 α
                  else
                    Eq407 α
                else
                  if i.val < 409 then
                    Eq408 α
                  else
                    Eq409 α

end

end SelfDistributive.Equations
