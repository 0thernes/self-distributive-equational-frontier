module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core

/-!
# Finite Zeropotent Shelves & Minimal Non-Medial Quandles (`SelfDistributive.FiniteZeropotent`)

Two cornerstone structural results for the finite-vs-infinite equational frontier:

1. **Constructive Ježek–Dehornoy Finite Collapse (`jezek_finite_e316_implies_3trivial`):**
   Every *finite* left self-distributive shelf satisfying `E316` (`x ▷ x = y ▷ (y ▷ z)`)
   — and hence every finite zeropotent LD-groupoid (`E367`: `x ▷ x = (y ▷ y) ▷ y`) —
   is 3-trivial (`x ▷ x = a ▷ (b ▷ c)`, i.e. `E320` and `E313`).
   Our proof uses constructive finite Pigeonhole on `Fin (n + 1) → Fin n` with
   **zero `Classical.choice`** (axioms strictly within `[propext, Quot.sound]`).
   By contrast, Dehornoy (1998, *Comm. Algebra* 26, 1967–1978) proved that infinite
   free zeropotent LD-groupoids are *not* 3-trivial, establishing the exact
   finite-vs-infinite equational separation at chiral order 3.

2. **Minimal Non-Medial Quandle of Order 4 (`nonMedialQuandle4`):**
   Every quandle of order `n ≤ 3` is medial (`(x ▷ y) ▷ (z ▷ w) = (x ▷ z) ▷ (y ▷ w)`),
   whereas at order 4 there exists a non-medial involutory quandle (`nonMedialQ4Magma`,
   formed by adjoining an isolated fixed point `1` to the dihedral kei `R_3` on `{0, 2, 3}`,
   violating mediality at `(0, 2, 1, 3)`).
-/

namespace SelfDistributive.FiniteZeropotent

open SelfDistributive

@[expose] public section

-- ============================================================================
-- Part 1: Constructive Pigeonhole on `Fin (n + 1) → Fin n` (0 axioms)
-- ============================================================================

/-- Constructive finite Pigeonhole: every function `Fin (n + 1) → Fin n` has a
strict collision `i < j` with `f i = f j`. Zero axioms (`[]`). -/
theorem fin_pigeonhole_lt :
    ∀ (n : Nat) (f : Fin (n + 1) → Fin n),
      ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j
  | 0, f => nomatch (f ⟨0, Nat.zero_lt_one⟩)
  | n + 1, f => by
    -- Either some `k < n + 1` collides with the last input `last = n + 1`,
    -- or every `k < n + 1` avoids `f last` and can be punctured into `Fin n`.
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let rec findHit : ∀ (m : Nat), m ≤ n + 1 →
        (∃ i : Fin (n + 2), i.val < m ∧ f i = f last) ∨
        (∀ i : Fin (n + 2), i.val < m → f i ≠ f last)
      | 0, _ => Or.inr (fun i hi => nomatch (Nat.not_lt_zero i.val hi))
      | m + 1, hm =>
        let cur : Fin (n + 2) := ⟨m, by omega⟩
        if hEq : f cur = f last then
          Or.inl ⟨cur, Nat.lt_succ_self m, hEq⟩
        else
          match findHit m (Nat.le_of_succ_le hm) with
          | Or.inl ⟨i, hi, hfi⟩ => Or.inl ⟨i, Nat.lt_trans hi (Nat.lt_succ_self m), hfi⟩
          | Or.inr hall =>
            Or.inr fun i hi => by
              cases Nat.lt_succ_iff_lt_or_eq.mp hi with
              | inl hlt => exact hall i hlt
              | inr heq =>
                have hcur : i = cur := Fin.ext heq
                rw [hcur]
                exact hEq
    match findHit (n + 1) (Nat.le_refl (n + 1)) with
    | Or.inl ⟨i, hi, hfi⟩ =>
      exact ⟨i, last, hi, hfi⟩
    | Or.inr hAvoid =>
      -- Puncture the codomain around `f last` to map `Fin (n + 1) → Fin n`.
      let p : Nat := (f last).val
      let g : Fin (n + 1) → Fin n := fun k =>
        let y := f ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (n + 1))⟩
        if hlt : y.val < p then
          ⟨y.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ (f last).isLt)⟩
        else
          ⟨y.val - 1, by
            have hne : y.val ≠ p := fun h =>
              hAvoid ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (n + 1))⟩ k.isLt (Fin.ext h)
            have hgt : p < y.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
            have hypos : 0 < y.val := Nat.lt_of_le_of_lt (Nat.zero_le p) hgt
            have hylt : y.val < n + 1 := y.isLt
            omega⟩
      have ⟨i, j, hij, hgij⟩ := fin_pigeonhole_lt n g
      let i' : Fin (n + 2) := ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (n + 1))⟩
      let j' : Fin (n + 2) := ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (n + 1))⟩
      have hfi_ne : (f i').val ≠ p := fun h => hAvoid i' i.isLt (Fin.ext h)
      have hfj_ne : (f j').val ≠ p := fun h => hAvoid j' j.isLt (Fin.ext h)
      have hval : (g i).val = (g j).val := congrArg Fin.val hgij
      have hfij : f i' = f j' := by
        apply Fin.ext
        have hgi : (g i).val = if (f i').val < p then (f i').val else (f i').val - 1 := by
          dsimp only [g, i']
          split <;> rfl
        have hgj : (g j).val = if (f j').val < p then (f j').val else (f j').val - 1 := by
          dsimp only [g, j']
          split <;> rfl
        rw [hgi, hgj] at hval
        split at hval <;> split at hval <;> omega
      exact ⟨i', j', hij, hfij⟩

-- ============================================================================
-- Part 2: Ježek's Finite Zeropotent LD Theorem (Generalized to E316, 0 axioms)
-- ============================================================================

/-- Recursive generator sequence `aSeq` for Ježek's finite 3-triviality proof:
`a_0 = a`, `a_1 = a ▷ b`, `a_{k+2} = a_{k+1} ▷ a_k`. -/
def aSeq {α : Type} [Magma α] (a b : α) : Nat → α
  | 0 => a
  | 1 => a ▷ b
  | k + 2 => aSeq a b (k + 1) ▷ aSeq a b k

/-- Companion sequence `bSeq`: `b_0 = b ▷ c`, `b_{k+1} = a_k ▷ c`. -/
def bSeq {α : Type} [Magma α] (a b c : α) : Nat → α
  | 0 => b ▷ c
  | k + 1 => aSeq a b k ▷ c

/-- Invariant: `a_k ▷ b_k = a ▷ (b ▷ c)` for all `k` in any LD shelf. -/
theorem aSeq_bSeq_invariant {α : Type} [Magma α] (hLD : IsShelf α) (a b c : α) :
    ∀ k : Nat, aSeq a b k ▷ bSeq a b c k = a ▷ (b ▷ c)
  | 0 => rfl
  | 1 => (hLD a b c).symm
  | k + 2 => by
    have ih := aSeq_bSeq_invariant hLD a b c (k + 1)
    change (aSeq a b (k + 1) ▷ aSeq a b k) ▷ (aSeq a b (k + 1) ▷ c) = a ▷ (b ▷ c)
    rw [← hLD (aSeq a b (k + 1)) (aSeq a b k) c]
    exact ih

/-- Forward annihilation lemma for `aSeq` under `E316` (`x ▷ x = y ▷ (y ▷ z)`):
for every `i` and every `r ≥ 1`, `a_{i+1} ▷ a_{i+1+r} = z0 ▷ z0`. -/
theorem aSeq_forward_zero {α : Type} [Magma α] (hLD : IsShelf α)
    (h316 : ∀ x y z : α, x ▷ x = y ▷ (y ▷ z)) (a b z0 : α) :
    ∀ r : Nat, ∀ i : Nat, aSeq a b (i + 1) ▷ aSeq a b (i + 1 + (r + 1)) = z0 ▷ z0 := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro i
    have hsq : ∀ x : α, x ▷ x = z0 ▷ z0 := fun x =>
      (h316 x z0 z0).trans (h316 z0 z0 z0).symm
    have hdd : ∀ x y : α, x ▷ (x ▷ y) = z0 ▷ z0 := fun x y => (h316 z0 x y).symm
    cases r with
    | zero =>
      change aSeq a b (i + 1) ▷ (aSeq a b (i + 1) ▷ aSeq a b i) = z0 ▷ z0
      exact hdd (aSeq a b (i + 1)) (aSeq a b i)
    | succ r' =>
      cases r' with
      | zero =>
        change aSeq a b (i + 1) ▷ (aSeq a b (i + 2) ▷ aSeq a b (i + 1)) = z0 ▷ z0
        rw [hLD (aSeq a b (i + 1)) (aSeq a b (i + 2)) (aSeq a b (i + 1))]
        have h1 : aSeq a b (i + 1) ▷ aSeq a b (i + 2) = z0 ▷ z0 :=
          ih 0 (Nat.zero_lt_succ 0) i
        rw [h1, hsq (aSeq a b (i + 1)), hsq (z0 ▷ z0)]
      | succ r'' =>
        change aSeq a b (i + 1) ▷
          (aSeq a b (i + 1 + (r'' + 2)) ▷ aSeq a b (i + 1 + (r'' + 1))) = z0 ▷ z0
        rw [hLD (aSeq a b (i + 1)) (aSeq a b (i + 1 + (r'' + 2))) (aSeq a b (i + 1 + (r'' + 1)))]
        have h1 : aSeq a b (i + 1) ▷ aSeq a b (i + 1 + (r'' + 2)) = z0 ▷ z0 :=
          ih (r'' + 1) (Nat.lt_succ_self (r'' + 1)) i
        have h2 : aSeq a b (i + 1) ▷ aSeq a b (i + 1 + (r'' + 1)) = z0 ▷ z0 :=
          ih r'' (Nat.lt_trans (Nat.lt_succ_self r'') (Nat.lt_succ_self (r'' + 1))) i
        rw [h1, h2, hsq (z0 ▷ z0)]

/-- Forward annihilation of `bSeq`: for every `i` and every `r ≥ 1`,
`a_{i+1} ▷ b_{i+1+r} = z0 ▷ z0`. -/
theorem aSeq_bSeq_forward_zero {α : Type} [Magma α] (hLD : IsShelf α)
    (h316 : ∀ x y z : α, x ▷ x = y ▷ (y ▷ z)) (a b c z0 : α) (i r : Nat) :
    aSeq a b (i + 1) ▷ bSeq a b c (i + 1 + (r + 1)) = z0 ▷ z0 := by
  have hsq : ∀ x : α, x ▷ x = z0 ▷ z0 := fun x =>
    (h316 x z0 z0).trans (h316 z0 z0 z0).symm
  have hdd : ∀ x y : α, x ▷ (x ▷ y) = z0 ▷ z0 := fun x y => (h316 z0 x y).symm
  cases r with
  | zero =>
    change aSeq a b (i + 1) ▷ (aSeq a b (i + 1) ▷ c) = z0 ▷ z0
    exact hdd (aSeq a b (i + 1)) c
  | succ r' =>
    change aSeq a b (i + 1) ▷ (aSeq a b (i + 1 + (r' + 1)) ▷ c) = z0 ▷ z0
    calc
      aSeq a b (i + 1) ▷ (aSeq a b (i + 1 + (r' + 1)) ▷ c)
          = (aSeq a b (i + 1) ▷ aSeq a b (i + 1 + (r' + 1))) ▷ (aSeq a b (i + 1) ▷ c) :=
            hLD (aSeq a b (i + 1)) (aSeq a b (i + 1 + (r' + 1))) c
      _ = (z0 ▷ z0) ▷ (aSeq a b (i + 1) ▷ c) := by
            rw [aSeq_forward_zero hLD h316 a b z0 r' i]
      _ = (aSeq a b (i + 1) ▷ aSeq a b (i + 1)) ▷ (aSeq a b (i + 1) ▷ c) := by
            rw [hsq (aSeq a b (i + 1))]
      _ = aSeq a b (i + 1) ▷ (aSeq a b (i + 1) ▷ c) :=
            (hLD (aSeq a b (i + 1)) (aSeq a b (i + 1)) c).symm
      _ = z0 ▷ z0 := hdd (aSeq a b (i + 1)) c

/-- **Generalized Finite Ježek Theorem (0 axioms):**
Every finite shelf on `Fin n` satisfying `E316` (`x ▷ x = y ▷ (y ▷ z)`) is
3-trivial (`x ▷ x = a ▷ (b ▷ c)`, i.e. `E320`). -/
theorem jezek_finite_e316_implies_3trivial {n : Nat} [Magma (Fin n)]
    (hLD : IsShelf (Fin n))
    (h316 : ∀ x y z : Fin n, x ▷ x = y ▷ (y ▷ z)) :
    ∀ x a b c : Fin n, x ▷ x = a ▷ (b ▷ c) := by
  intro x a b c
  let f : Fin (n + 1) → Fin n := fun k => aSeq a b (k.val + 1)
  have ⟨i, j, hij, hfij⟩ := fin_pigeonhole_lt n f
  have hdiff : j.val + 1 = (i.val + 1) + ((j.val - i.val - 1) + 1) := by omega
  have h1 : a ▷ (b ▷ c) = aSeq a b (j.val + 1) ▷ bSeq a b c (j.val + 1) :=
    (aSeq_bSeq_invariant hLD a b c (j.val + 1)).symm
  have h2 : aSeq a b (j.val + 1) = aSeq a b (i.val + 1) := hfij.symm
  rw [h2, hdiff] at h1
  rw [aSeq_bSeq_forward_zero hLD h316 a b c x i.val (j.val - i.val - 1)] at h1
  exact h1.symm

/-- `E316 ⟹_fin E313` (`x ▷ x = y ▷ (x ▷ z)`), exact finite-shelf closure edge. -/
theorem jezek_finite_e316_implies_e313 {n : Nat} [Magma (Fin n)]
    (hLD : IsShelf (Fin n))
    (h316 : ∀ x y z : Fin n, x ▷ x = y ▷ (y ▷ z)) :
    ∀ x y z : Fin n, x ▷ x = y ▷ (x ▷ z) := fun x y z =>
  jezek_finite_e316_implies_3trivial hLD h316 x y x z

/-- `LD + E367` (`x ▷ x = (y ▷ y) ▷ y`) unconditionally implies `E316` (`x ▷ x = y ▷ (y ▷ z)`). -/
theorem ld_e367_implies_e316 {α : Type} [Magma α] (hLD : IsShelf α)
    (h367 : ∀ x y : α, x ▷ x = (y ▷ y) ▷ y) :
    ∀ x y z : α, x ▷ x = y ▷ (y ▷ z) := by
  intro x y z
  have hsq : ∀ u v : α, u ▷ u = v ▷ v := fun u v =>
    (h367 u u).trans (h367 v u).symm
  have h0r : ∀ u v : α, (u ▷ u) ▷ v = u ▷ u := fun u v =>
    calc
      (u ▷ u) ▷ v = (v ▷ v) ▷ v := by rw [hsq u v]
      _ = u ▷ u := (h367 u v).symm
  calc
    x ▷ x = y ▷ y := hsq x y
    _ = (y ▷ y) ▷ (y ▷ z) := (h0r y (y ▷ z)).symm
    _ = y ▷ (y ▷ z) := (hLD y y z).symm

/-- **Ježek's 1997 Theorem (`E367 ⟹_fin E313`, 0 axioms):**
Every finite zeropotent LD-groupoid is 3-trivial. -/
theorem jezek_finite_e367_implies_e313 {n : Nat} [Magma (Fin n)]
    (hLD : IsShelf (Fin n))
    (h367 : ∀ x y : Fin n, x ▷ x = (y ▷ y) ▷ y) :
    ∀ x y z : Fin n, x ▷ x = y ▷ (x ▷ z) :=
  jezek_finite_e316_implies_e313 hLD (ld_e367_implies_e316 hLD h367)

-- ============================================================================
-- Part 3: Minimal Non-Medial Quandle of Order 4 (Track 3)
-- ============================================================================

/-- Minimal non-medial quandle of order 4:
`0 ▷ · = (0, 1, 3, 2)`, `1 ▷ · = id`, `2 ▷ · = (3, 1, 2, 0)`, `3 ▷ · = (2, 1, 0, 3)`.
Note that `1` acts trivially, while `{0, 2, 3}` acts as the dihedral quandle `R_3`
fixing `1`; mediality fails at `(0, 1, 2, 3)`. -/
def nonMedialQ4Op (x y : Fin 4) : Fin 4 :=
  match x.val, y.val with
  | 0, 0 => ⟨0, by decide⟩ | 0, 1 => ⟨1, by decide⟩ | 0, 2 => ⟨3, by decide⟩ | 0, 3 => ⟨2, by decide⟩
  | 1, 0 => ⟨0, by decide⟩ | 1, 1 => ⟨1, by decide⟩ | 1, 2 => ⟨2, by decide⟩ | 1, 3 => ⟨3, by decide⟩
  | 2, 0 => ⟨3, by decide⟩ | 2, 1 => ⟨1, by decide⟩ | 2, 2 => ⟨2, by decide⟩ | 2, 3 => ⟨0, by decide⟩
  | 3, 0 => ⟨2, by decide⟩ | 3, 1 => ⟨1, by decide⟩ | 3, 2 => ⟨0, by decide⟩ | 3, 3 => ⟨3, by decide⟩
  | _, _ => ⟨0, by decide⟩

@[instance_reducible]
def nonMedialQ4Magma : Magma (Fin 4) := ⟨nonMedialQ4Op⟩

/-- `nonMedialQ4Magma` is an involutory quandle (`IsQuandle ∧ IsInvolutoryKei`) that
violates mediality `(x ▷ y) ▷ (z ▷ w) = (x ▷ z) ▷ (y ▷ w)` at `(0, 2, 1, 3)`:
`(0 ▷ 2) ▷ (1 ▷ 3) = 3 ▷ 3 = 3`, while `(0 ▷ 1) ▷ (2 ▷ 3) = 1 ▷ 0 = 0 ≠ 3`. -/
theorem nonMedialQ4_isQuandle_not_medial :
    @IsQuandle (Fin 4) nonMedialQ4Magma ∧
    @IsInvolutoryKei (Fin 4) nonMedialQ4Magma ∧
    ¬ @IsMedial (Fin 4) nonMedialQ4Magma := by
  letI : Magma (Fin 4) := nonMedialQ4Magma
  have hQ : IsQuandle (Fin 4) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x y z; revert x y z; decide
    · refine ⟨fun x y1 y2 h => ?_, fun x z => ?_⟩
      · revert x y1 y2 h
        decide
      · exact ⟨x ▷ z, by revert x z; decide⟩
    · intro x; revert x; decide
  refine ⟨hQ, ⟨hQ.1.1, hQ.2, ?_⟩, ?_⟩
  · intro x y; revert x y; decide
  · intro hMed
    have h := hMed ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    exact (by decide : nonMedialQ4Op (nonMedialQ4Op ⟨0, by decide⟩ ⟨2, by decide⟩)
        (nonMedialQ4Op ⟨1, by decide⟩ ⟨3, by decide⟩) ≠
      nonMedialQ4Op (nonMedialQ4Op ⟨0, by decide⟩ ⟨1, by decide⟩)
        (nonMedialQ4Op ⟨2, by decide⟩ ⟨3, by decide⟩)) h

end

end SelfDistributive.FiniteZeropotent
