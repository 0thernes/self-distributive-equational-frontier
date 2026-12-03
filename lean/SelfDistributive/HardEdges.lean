module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core

/-!
# Hand-Crafted Zero-Axiom Proofs for Deep Chiral LD Edges (`SelfDistributive.HardEdges`)

Short, human-readable, zero-axiom (`[]`) equational proofs for the eight deep
chiral order-<=3 LD implications that lie beyond bounded congruence closure and
given-clause paramodulation budgets. Each theorem depends strictly on `[]` (no
`propext`, no `Classical.choice`, no `Quot.sound`).
-/

namespace SelfDistributive.HardEdges

open SelfDistributive

@[expose] public section

/-- `E233 (x = (y ▷ (y ▷ z)) ▷ x) ⟹ E4 (x = y ▷ x)` (Left-Identity Bootstrap, 0 axioms). -/
theorem e233_implies_e4 {α : Type} [Magma α]
    (h : ∀ x y z : α, x = (y ▷ (y ▷ z)) ▷ x) : ∀ x y : α, x = y ▷ x := by
  intro x y
  let e : α := x ▷ (x ▷ x)
  have he : ∀ u : α, e ▷ u = u := fun u => (h u x x).symm
  have h1 := h x e y
  rw [he y, he y] at h1
  exact h1

/-- `E285 (x = ((y ▷ y) ▷ z) ▷ x) ⟹ E4 (x = y ▷ x)` (Left-Identity Bootstrap, 0 axioms). -/
theorem e285_implies_e4 {α : Type} [Magma α]
    (h : ∀ x y z : α, x = ((y ▷ y) ▷ z) ▷ x) : ∀ x y : α, x = y ▷ x := by
  intro x y
  let e : α := (x ▷ x) ▷ x
  have he : ∀ u : α, e ▷ u = u := fun u => (h u x x).symm
  have h1 := h x e y
  rw [he e, he y] at h1
  exact h1

/-- `E245 (x = (y ▷ (z ▷ z)) ▷ x) ⟹ E30 (x = (y ▷ y) ▷ x)` (Left-Identity Bootstrap, 0 axioms). -/
theorem e245_implies_e30 {α : Type} [Magma α]
    (h : ∀ x y z : α, x = (y ▷ (z ▷ z)) ▷ x) : ∀ x y : α, x = (y ▷ y) ▷ x := by
  intro x y
  let e : α := x ▷ (x ▷ x)
  have he : ∀ u : α, e ▷ u = u := fun u => (h u x x).symm
  have h1 := h x e y
  rw [he (y ▷ y)] at h1
  exact h1

/-- `E213 (x = (x ▷ (y ▷ z)) ▷ x) ⟹ E24 (x = (x ▷ y) ▷ x)` (One-line self-feed, 0 axioms). -/
theorem e213_implies_e24 {α : Type} [Magma α]
    (h : ∀ x y z : α, x = (x ▷ (y ▷ z)) ▷ x) : ∀ x y : α, x = (x ▷ y) ▷ x := by
  intro x y
  have hy : (y ▷ (y ▷ y)) ▷ y = y := (h y y y).symm
  have h1 := h x (y ▷ (y ▷ y)) y
  rw [hy] at h1
  exact h1

/-- `E223 (x = (y ▷ (x ▷ z)) ▷ x) ⟹ E24 (x = (x ▷ y) ▷ x)` (Two-line pure magma proof, 0 axioms). -/
theorem e223_implies_e24 {α : Type} [Magma α]
    (h : ∀ x y z : α, x = (y ▷ (x ▷ z)) ▷ x) : ∀ x y : α, x = (x ▷ y) ▷ x := by
  intro x y
  have h1 : (x ▷ ((x ▷ y) ▷ (x ▷ y))) ▷ (x ▷ y) = x ▷ y := (h (x ▷ y) x (x ▷ y)).symm
  have h2 := h x (x ▷ ((x ▷ y) ▷ (x ▷ y))) y
  rw [h1] at h2
  exact h2

/-- `LD + E223 (x = (y ▷ (x ▷ z)) ▷ x) ⟹ E311 (x ▷ x = y ▷ (x ▷ x))` (0 axioms). -/
theorem e223_implies_e311 {α : Type} [Magma α] (hLD : IsShelf α)
    (h : ∀ x y z : α, x = (y ▷ (x ▷ z)) ▷ x) : ∀ x y : α, x ▷ x = y ▷ (x ▷ x) := by
  intro x y
  let s : α := x ▷ x
  let u : α := y ▷ s
  have hux : u ▷ x = x := (h x y x).symm
  have hus : u ▷ s = s := by
    change u ▷ (x ▷ x) = x ▷ x
    rw [hLD u x x, hux]
  have hsu : s ▷ u = u := by
    have h1 := (h u x x).symm
    rw [hux] at h1
    exact h1
  have hsx : s ▷ x = x := by
    have h1 := (h x u x).symm
    rw [hus] at h1
    exact h1
  have hss : s ▷ s = s := by
    change s ▷ (x ▷ x) = x ▷ x
    rw [hLD s x x, hsx]
  have hxu : x ▷ u = u := by
    have h1 := (h u u x).symm
    rw [hux, hux] at h1
    exact h1
  have huy : u ▷ y = y := by
    have h1 := (h y x s).symm
    change (x ▷ u) ▷ y = y at h1
    rw [hxu] at h1
    exact h1
  have husy : u ▷ (s ▷ y) = s ▷ y := by
    rw [hLD u s y, hus, huy]
  have hsys : (s ▷ y) ▷ s = s := by
    have h1 := (h s u y).symm
    rw [husy] at h1
    exact h1
  have hsu_eq_s : s ▷ u = s := by
    change s ▷ (y ▷ s) = s
    rw [hLD s y s, hss, hsys]
  exact hsu_eq_s.symm.trans hsu

/-- `LD + E223 (x = (y ▷ (x ▷ z)) ▷ x) ⟹ E30 (x = (y ▷ y) ▷ x)` (3-line corollary of `E311`, 0 axioms). -/
theorem e223_implies_e30 {α : Type} [Magma α] (hLD : IsShelf α)
    (h : ∀ x y z : α, x = (y ▷ (x ▷ z)) ▷ x) : ∀ x y : α, x = (y ▷ y) ▷ x := by
  intro x y
  have h311 := e223_implies_e311 hLD h
  have h1 : x ▷ (y ▷ y) = y ▷ y := (h311 y x).symm
  have h2 : y ▷ (y ▷ y) = y ▷ y := (h311 y y).symm
  have h3 := h x y (y ▷ y)
  rw [h1, h2] at h3
  exact h3

/-- `LD + E204 (x = (x ▷ (x ▷ y)) ▷ x) ⟹ E22 (x = (x ▷ x) ▷ x)` (0 axioms). -/
theorem e204_implies_e22 {α : Type} [Magma α] (hLD : IsShelf α)
    (h : ∀ x y : α, x = (x ▷ (x ▷ y)) ▷ x) : ∀ x : α, x = (x ▷ x) ▷ x := by
  intro x
  let s : α := x ▷ x
  let t : α := x ▷ s
  let a : α := s ▷ x
  have htx : t ▷ x = x := (h x x).symm
  have hts : t ▷ s = s := by
    change t ▷ (x ▷ x) = x ▷ x
    rw [hLD t x x, htx]
  have hss : s ▷ s = t := by
    change (x ▷ x) ▷ (x ▷ x) = x ▷ (x ▷ x)
    exact (hLD x x x).symm
  have hta : t ▷ a = a := by
    change t ▷ (s ▷ x) = s ▷ x
    rw [hLD t s x, hts, htx]
  have hsa : s ▷ a = a := by
    change s ▷ (s ▷ x) = s ▷ x
    rw [hLD s s x, hss, hta]
  have has : a ▷ s = s := by
    have h1 := (h s x).symm
    change (s ▷ a) ▷ s = s at h1
    rw [hsa] at h1
    exact h1
  have hxa : x ▷ a = s := by
    change x ▷ (s ▷ x) = s
    rw [hLD x s x]
    exact hts
  have haa : a ▷ a = t := by
    have h1 : s ▷ (x ▷ a) = a ▷ (s ▷ a) := hLD s x a
    rw [hxa, hss, hsa] at h1
    exact h1.symm
  have hxt : x ▷ t = t := by
    have h1 := (h t x).symm
    rw [htx, htx] at h1
    exact h1
  have hst : s ▷ t = t := by
    have h1 : x ▷ t = s ▷ t := by
      change x ▷ (x ▷ s) = (x ▷ x) ▷ (x ▷ s)
      exact hLD x x s
    exact h1.symm.trans hxt
  have hat : a ▷ t = t := by
    have h1 : s ▷ t = a ▷ (s ▷ s) := by
      change s ▷ (x ▷ s) = (s ▷ x) ▷ (s ▷ s)
      exact hLD s x s
    rw [hst, hss] at h1
    exact h1.symm
  have haxt : (a ▷ x) ▷ t = t := by
    have h1 : a ▷ (x ▷ t) = (a ▷ x) ▷ (a ▷ t) := hLD a x t
    rw [hxt, hat] at h1
    exact h1.symm
  have has_eq_t : a ▷ s = t := by
    calc
      a ▷ s = a ▷ (x ▷ a) := by rw [hxa]
      _ = (a ▷ x) ▷ (a ▷ a) := hLD a x a
      _ = (a ▷ x) ▷ t := by rw [haa]
      _ = t := haxt
  have hst_eq : t = s := has_eq_t.symm.trans has
  calc
    x = t ▷ x := htx.symm
    _ = s ▷ x := by rw [hst_eq]

/-- `LD + E370 (x ▷ x = (y ▷ z) ▷ y) ⟹ E320 (x ▷ x = a ▷ (b ▷ c))` (unconditional 3-triviality in ALL shelves, 0 axioms). -/
theorem e370_implies_3trivial {α : Type} [Magma α] (hLD : IsShelf α)
    (h370 : ∀ x y z : α, x ▷ x = (y ▷ z) ▷ y) :
    ∀ x a b c : α, x ▷ x = a ▷ (b ▷ c) := by
  intro x a b c
  have hsq : ∀ u v : α, u ▷ u = v ▷ v := fun u v =>
    (h370 u u u).trans (h370 v u u).symm
  have h0r : ∀ w : α, (x ▷ x) ▷ w = x ▷ x := fun w => by
    calc
      (x ▷ x) ▷ w = (w ▷ w) ▷ w := by rw [hsq x w]
      _ = x ▷ x := (h370 x w w).symm
  calc
    x ▷ x = (x ▷ x) ▷ ((a ▷ b) ▷ c) := (h0r ((a ▷ b) ▷ c)).symm
    _ = ((a ▷ b) ▷ a) ▷ ((a ▷ b) ▷ c) := by rw [h370 x a b]
    _ = (a ▷ b) ▷ (a ▷ c) := (hLD (a ▷ b) a c).symm
    _ = a ▷ (b ▷ c) := (hLD a b c).symm

/-- `E289 (x = (((y ▷ z) ▷ x) ▷ x)) ⟹ E27 (x = ((y ▷ x) ▷ x))` (Two-line self-feed, 0 axioms). -/
theorem e289_implies_e27 {α : Type} [Magma α]
    (h : ∀ x y z : α, x = (((y ▷ z) ▷ x) ▷ x)) : ∀ x y : α, x = ((y ▷ x) ▷ x) := by
  intro x y
  have hy : (((y ▷ y) ▷ y) ▷ y) = y := (h y y y).symm
  have h1 := h x ((y ▷ y) ▷ y) y
  rw [hy] at h1
  exact h1

/-- `LD + E393 (x ▷ y = (z ▷ x) ▷ x) ⟹ E40 (x ▷ x = y ▷ z)` (0 axioms). -/
theorem e393_implies_e40 {α : Type} [Magma α] (hLD : IsShelf α)
    (h : ∀ x y z : α, x ▷ y = (z ▷ x) ▷ x) : ∀ x y z : α, x ▷ x = y ▷ z := by
  intro x y z
  have hr : ∀ u a b : α, u ▷ a = u ▷ b := fun u a b => (h u a u).trans (h u b u).symm
  calc
    x ▷ x = (y ▷ x) ▷ x := h x x y
    _ = (y ▷ x) ▷ (y ▷ x) := hr (y ▷ x) x (y ▷ x)
    _ = y ▷ (x ▷ x) := (hLD y x x).symm
    _ = y ▷ z := hr y (x ▷ x) z

/-- `LD + E395 (x ▷ y = (z ▷ x) ▷ z) ⟹ E40 (x ▷ x = y ▷ z)` (0 axioms). -/
theorem e395_implies_e40 {α : Type} [Magma α] (hLD : IsShelf α)
    (h : ∀ x y z : α, x ▷ y = (z ▷ x) ▷ z) : ∀ x y z : α, x ▷ x = y ▷ z := by
  intro x y z
  have hr : ∀ u a b : α, u ▷ a = u ▷ b := fun u a b => (h u a u).trans (h u b u).symm
  calc
    x ▷ x = (y ▷ x) ▷ y := h x x y
    _ = (y ▷ x) ▷ (y ▷ x) := hr (y ▷ x) y (y ▷ x)
    _ = y ▷ (x ▷ x) := (hLD y x x).symm
    _ = y ▷ z := hr y (x ▷ x) z

/-- `LD + E396 (x ▷ y = (z ▷ x) ▷ w) ⟹ E40 (x ▷ x = y ▷ z)` (0 axioms). -/
theorem e396_implies_e40 {α : Type} [Magma α] (hLD : IsShelf α)
    (h : ∀ x y z w : α, x ▷ y = (z ▷ x) ▷ w) : ∀ x y z : α, x ▷ x = y ▷ z :=
  e393_implies_e40 hLD (fun x y z => h x y z x)

end

end SelfDistributive.HardEdges
