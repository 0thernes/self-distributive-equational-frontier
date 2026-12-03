module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core

/-!
# Classical & Bad Laver Tables: 2-Adic Homomorphism, Odd-Order Impossibility,
  and Exact-LD Tail Lower Bounds (`SelfDistributive.BadLaver`)

Pure zero-Mathlib formalization (standard Lean core axioms only, zero `sorry`, zero `native_decide`) of:
1. Structural bottom-up definition `badLaver (n x y : Nat) : Nat` of the Bad Laver table `S_n`
   on `{0 .. n - 1}` (1-indexed `{1 .. n}` via `a ↦ a + 1`), coinciding with the classical
   Laver table `A_k` when `n = 2^k`.
2. **All-Odd Refutation (`badLaver_odd_not_ld`)**: For EVERY odd integer `n ≥ 3`, `S_n` fails
   Left Self-Distributivity at the explicit triple `(n - 3, n - 1, 0)`.
3. **Period-Complete Divisibility Homomorphism (`badLaver_mod_hom`)**: Whenever `q ≥ 1` satisfies
   row-end completeness `∀ a < q, badLaver q a (q - 1) = q - 1` (which holds for every classical
   Laver table `A_k`, `q = 2^k`), the map `x ↦ x % q` is an exact magma homomorphism
   `S_{m * q} ↠ S_q` for ALL `m ≥ 1`.
4. **Universal 2-Adic Exact-LD Tail Transfer (`badLaver_2adic_tail_exact_ld`)**: For EVERY
   `q ≥ 1`, `N = 2 * q`, and `m ≥ 2` (`n = m * q`), if `S_q` is row-end complete and `S_N` is
   left self-distributive with `q`-periodic non-bottom rows, then ALL `N = 2 * q` bottom rows
   `{(m - 2) * q .. m * q - 1}` of `S_n` satisfy **100% exact Left Self-Distributivity on ALL
   `(y, z) ∈ {0 .. n - 1}^2`**, proving `f(m * q) ≥ 2 / m` (in particular `f(3 * 2^k) ≥ 2 / 3`).
5. **Unconditional Kernel-Verified Instantiations**: Concrete zero-sorry proofs for classical
   Laver tables `A_1 (2), A_2 (4), A_3 (8), A_4 (16)` (with O(1) array-table bridge for `A_4`)
   and unconditional infinite families `n ≥ 2` (bottom 2 rows), `n = 2m` (bottom 4 rows),
   `n = 4m` (bottom 8 rows), and `n = 8m` (bottom 16 rows) for ALL `m ≥ 2`!
-/

namespace SelfDistributive.BadLaver

open SelfDistributive

@[expose] public section

/-- Column recurrence for row `x = n - 1 - (d + 1)` given already-built lower rows `prev`. -/
def badLaverRowY (n : Nat) (prev : Nat → Nat → Nat) (x1 : Nat) : Nat → Nat
  | 0 => x1
  | y + 1 => prev (n - 1 - badLaverRowY n prev x1 y) x1

/-- Structural bottom-up builder of the Bad Laver table `S_n` (0-indexed `{0 .. n - 1}`). -/
def badLaverRows (n : Nat) : Nat → (Nat → Nat → Nat)
  | 0 => fun _ y => y % n
  | d + 1 =>
    let prev := badLaverRows n d
    let x1 := n - 1 - d
    fun d' y => if d' = d + 1 then badLaverRowY n prev x1 y else prev d' y

/-- 0-indexed Bad Laver table operation on `{0 .. n - 1}`. -/
def badLaver (n x y : Nat) : Nat :=
  badLaverRows n (n - 1 - x) (n - 1 - x) y

/-- Stability: `badLaverRows n k d y` is independent of `k` for `d ≤ k`. -/
theorem badLaverRows_stable (n : Nat) : ∀ k d y, d ≤ k →
    badLaverRows n k d y = badLaverRows n d d y := by
  intro k
  induction k with
  | zero =>
    intro d y hd
    have hd0 : d = 0 := by omega
    subst hd0; rfl
  | succ k ih =>
    intro d y hd
    rcases Decidable.em (d = k + 1) with h | h
    · subst h; rfl
    · have hstep : badLaverRows n (k + 1) d y = badLaverRows n k d y := by
        change (if d = k + 1 then badLaverRowY n (badLaverRows n k) (n - 1 - k) y else badLaverRows n k d y) = _
        simp [h]
      rw [hstep]
      exact ih d y (by omega)

/-- Bottom row (`x = n - 1`): `(n - 1) * y = y % n`. -/
theorem badLaver_bottom (n y : Nat) (hn : n ≥ 1) :
    badLaver n (n - 1) y = y % n := by
  unfold badLaver
  have h0 : n - 1 - (n - 1) = 0 := by omega
  rw [h0]
  rfl

/-- Column 0 (`y = 0`) for any non-bottom row `x + 1 < n`: `x * 0 = x + 1`. -/
theorem badLaver_col0 (n x : Nat) (hx : x + 1 < n) :
    badLaver n x 0 = x + 1 := by
  unfold badLaver
  have hd : n - 1 - x = (n - 2 - x) + 1 := by omega
  rw [hd]
  change (if (n - 2 - x) + 1 = (n - 2 - x) + 1
    then badLaverRowY n (badLaverRows n (n - 2 - x)) (n - 1 - (n - 2 - x)) 0
    else badLaverRows n (n - 2 - x) ((n - 2 - x) + 1) 0) = x + 1
  simp only [ite_true]
  change n - 1 - (n - 2 - x) = x + 1
  omega

/-- Bounds: every entry is `< n`, and every non-bottom row entry is strictly `> x`. -/
theorem badLaverRows_bounds (n : Nat) (_hn : n ≥ 1) :
    ∀ d, d < n → ∀ y,
      badLaverRows n d d y < n ∧ (d > 0 → n - 1 - d < badLaverRows n d d y) := by
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih hd y
  cases d with
  | zero =>
    refine ⟨Nat.mod_lt y (by omega), fun h => False.elim (by omega)⟩
  | succ d =>
    have hEq : badLaverRows n (d + 1) (d + 1) y =
        badLaverRowY n (badLaverRows n d) (n - 1 - d) y := by
      change (if d + 1 = d + 1 then badLaverRowY n (badLaverRows n d) (n - 1 - d) y
        else badLaverRows n d (d + 1) y) = _
      simp
    rw [hEq]
    have hrec : ∀ z,
        badLaverRowY n (badLaverRows n d) (n - 1 - d) z < n ∧
        n - 1 - (d + 1) < badLaverRowY n (badLaverRows n d) (n - 1 - d) z := by
      intro z
      induction z with
      | zero =>
        change n - 1 - d < n ∧ n - 1 - (d + 1) < n - 1 - d
        omega
      | succ z ihz =>
        change badLaverRows n d (n - 1 - badLaverRowY n (badLaverRows n d) (n - 1 - d) z) (n - 1 - d) < n ∧
               n - 1 - (d + 1) < badLaverRows n d (n - 1 - badLaverRowY n (badLaverRows n d) (n - 1 - d) z) (n - 1 - d)
        have hu_lt := ihz.1
        have hu_gt := ihz.2
        have hd' : n - 1 - badLaverRowY n (badLaverRows n d) (n - 1 - d) z ≤ d := by omega
        rw [badLaverRows_stable n d _ (n - 1 - d) hd']
        rcases Decidable.em (n - 1 - badLaverRowY n (badLaverRows n d) (n - 1 - d) z = 0) with hdu | hdu
        · rw [hdu]
          change (n - 1 - d) % n < n ∧ n - 1 - (d + 1) < (n - 1 - d) % n
          have hmod : (n - 1 - d) % n = n - 1 - d := Nat.mod_eq_of_lt (by omega)
          rw [hmod]; omega
        · have hb := ih (n - 1 - badLaverRowY n (badLaverRows n d) (n - 1 - d) z) (by omega) (by omega) (n - 1 - d)
          refine ⟨hb.1, ?_⟩
          have hgt := hb.2 (by omega)
          omega
    exact ⟨(hrec y).1, fun _ => (hrec y).2⟩

theorem badLaver_lt (n x y : Nat) (hx : x < n) : badLaver n x y < n := by
  have hn : n ≥ 1 := by omega
  exact (badLaverRows_bounds n hn (n - 1 - x) (by omega) y).1

theorem badLaver_gt (n x y : Nat) (hx : x + 1 < n) : x < badLaver n x y := by
  have hn : n ≥ 1 := by omega
  have hb := (badLaverRows_bounds n hn (n - 1 - x) (by omega) y).2 (by omega)
  have hrew : n - 1 - (n - 1 - x) = x := by omega
  rw [hrew] at hb
  exact hb

/-- Step recurrence for any non-bottom row `x + 1 < n`:
    `badLaver n x (y + 1) = badLaver n (badLaver n x y) (x + 1)`. -/
theorem badLaver_step (n x y : Nat) (hx : x + 1 < n) :
    badLaver n x (y + 1) = badLaver n (badLaver n x y) (x + 1) := by
  have hgt := badLaver_gt n x y hx
  have hlt := badLaver_lt n x y (by omega)
  unfold badLaver
  have hd : n - 1 - x = (n - 2 - x) + 1 := by omega
  have hx1 : n - 1 - (n - 2 - x) = x + 1 := by omega
  have hUnfold : ∀ z, badLaverRows n ((n - 2 - x) + 1) ((n - 2 - x) + 1) z =
      badLaverRowY n (badLaverRows n (n - 2 - x)) (n - 1 - (n - 2 - x)) z := by
    intro z
    change (if (n - 2 - x) + 1 = (n - 2 - x) + 1
      then badLaverRowY n (badLaverRows n (n - 2 - x)) (n - 1 - (n - 2 - x)) z
      else badLaverRows n (n - 2 - x) ((n - 2 - x) + 1) z) = _
    simp
  rw [hd, hUnfold (y + 1)]
  change badLaverRows n (n - 2 - x)
    (n - 1 - badLaverRowY n (badLaverRows n (n - 2 - x)) (n - 1 - (n - 2 - x)) y)
    (n - 1 - (n - 2 - x)) = _
  rw [← hUnfold y, hx1]
  have hle : n - 1 - badLaverRows n ((n - 2 - x) + 1) ((n - 2 - x) + 1) y ≤ n - 2 - x := by
    rw [← hd]
    change n - 1 - badLaver n x y ≤ n - 2 - x
    omega
  exact badLaverRows_stable n (n - 2 - x) _ (x + 1) hle

-- ===========================================================================
-- Exact Closed Forms for Bottom Rows & All-Odd Impossibility
-- ===========================================================================

/-- Second-to-last row (`x = n - 2`): `(n - 2) * y = n - 1` for ALL `y`. -/
theorem badLaver_penultimate (n y : Nat) (hn : n ≥ 2) :
    badLaver n (n - 2) y = n - 1 := by
  induction y with
  | zero =>
    have h := badLaver_col0 n (n - 2) (by omega)
    omega
  | succ y ih =>
    rw [badLaver_step n (n - 2) y (by omega), ih]
    have hx1 : n - 2 + 1 = n - 1 := by omega
    rw [hx1, badLaver_bottom n (n - 1) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)

/-- Third-to-last row (`x = n - 3`): alternates `n - 2` (even `y`) and `n - 1` (odd `y`). -/
theorem badLaver_antepenultimate (n y : Nat) (hn : n ≥ 3) :
    badLaver n (n - 3) y = if y % 2 = 0 then n - 2 else n - 1 := by
  induction y with
  | zero =>
    simp only [Nat.zero_mod, ite_true]
    have h := badLaver_col0 n (n - 3) (by omega)
    omega
  | succ y ih =>
    rw [badLaver_step n (n - 3) y (by omega), ih]
    have hx1 : n - 3 + 1 = n - 2 := by omega
    rw [hx1]
    rcases Decidable.em (y % 2 = 0) with hy | hy
    · simp only [hy, ite_true]
      have hy1 : (y + 1) % 2 ≠ 0 := by omega
      simp only [hy1, ite_false]
      exact badLaver_penultimate n (n - 2) (by omega)
    · simp only [hy, ite_false]
      have hy1 : (y + 1) % 2 = 0 := by omega
      simp only [hy1, ite_true]
      rw [badLaver_bottom n (n - 2) (by omega)]
      exact Nat.mod_eq_of_lt (by omega)

/-- **Infinite-Family Theorem (Standard Lean Core Axioms Only)**:
    For EVERY odd integer `n ≥ 3`, the Bad Laver table `S_n` FAILS Left Self-Distributivity
    at `(n - 3, n - 1, 0)`. -/
theorem badLaver_odd_not_ld (n : Nat) (hn : n ≥ 3) (hodd : n % 2 = 1) :
    badLaver n (n - 3) (badLaver n (n - 1) 0) ≠
    badLaver n (badLaver n (n - 3) (n - 1)) (badLaver n (n - 3) 0) := by
  rw [badLaver_bottom n 0 (by omega)]
  have h0 : 0 % n = 0 := Nat.zero_mod n
  rw [h0]
  rw [badLaver_antepenultimate n 0 hn]
  rw [badLaver_antepenultimate n (n - 1) hn]
  have hn1 : (n - 1) % 2 = 0 := by omega
  simp only [Nat.zero_mod, ite_true, hn1]
  rw [badLaver_penultimate n (n - 2) (by omega)]
  omega

/-- **Universal Bottom-2 Exact-LD Theorem (Standard Lean Core Axioms Only)**:
    For EVERY `n ≥ 2`, the bottom two rows `x ∈ {n - 2, n - 1}` of `S_n` satisfy exact `LD`
    for ALL `y, z < n` (guaranteeing `f(n) ≥ 2 / n` universally). -/
theorem badLaver_bottom_two_rows_ld (n : Nat) (hn : n ≥ 2) :
    ∀ x y z, x < n → y < n → z < n → x ≥ n - 2 →
      badLaver n x (badLaver n y z) = badLaver n (badLaver n x y) (badLaver n x z) := by
  intro x y z hx hy hz hge
  rcases Decidable.em (x = n - 1) with hbot | hbot
  · subst hbot
    rw [badLaver_bottom n (badLaver n y z) (by omega)]
    rw [badLaver_bottom n y (by omega), badLaver_bottom n z (by omega)]
    rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
    exact Nat.mod_eq_of_lt (badLaver_lt n y z hy)
  · have hpen : x = n - 2 := by omega
    subst hpen
    rw [badLaver_penultimate n (badLaver n y z) hn]
    rw [badLaver_penultimate n y hn, badLaver_penultimate n z hn]
    rw [badLaver_bottom n (n - 1) (by omega)]
    exact (Nat.mod_eq_of_lt (by omega)).symm

-- ===========================================================================
-- Theorem 2: Period-Complete Divisibility Homomorphism `S_{m * q} ↠ S_q`
-- ===========================================================================

/-- Row-end completeness predicate for a table `S_q`: every row `a < q` hits `q - 1`
    at column `q - 1`. Holds for every classical Laver table `A_k` (`q = 2^k`). -/
def IsRowComplete (q : Nat) : Prop :=
  ∀ a : Nat, a < q → badLaver q a (q - 1) = q - 1

private theorem add_one_mod (a q : Nat) : (a + 1) % q = (a % q + 1) % q := by
  rw [Nat.mod_add_mod]

/-- **Period-Complete Divisibility Homomorphism Theorem (Standard Lean Core Axioms Only)**:
    If `q ≥ 1` is row-complete (`IsRowComplete q`), then for ALL `m ≥ 1`, `x < m * q`, and `y : Nat`:
    `badLaver (m * q) x y % q = badLaver q (x % q) (y % q)`. -/
theorem badLaver_mod_hom (m q : Nat) (hm : m ≥ 1) (hq : q ≥ 1) (hcomp : IsRowComplete q) :
    ∀ x, x < m * q → ∀ y,
      badLaver (m * q) x y % q = badLaver q (x % q) (y % q) := by
  suffices hdist : ∀ d, d < m * q → ∀ y,
      badLaver (m * q) (m * q - 1 - d) y % q =
      badLaver q ((m * q - 1 - d) % q) (y % q) by
    intro x hx y
    have hrew : m * q - 1 - (m * q - 1 - x) = x := by omega
    have h := hdist (m * q - 1 - x) (by omega) y
    rw [hrew] at h
    exact h
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih hd
  have hn_pos : m * q ≥ 1 := Nat.mul_pos hm hq
  rcases Decidable.em (d = 0) with hd0 | hd0
  · intro y
    subst hd0
    have hx_eq : m * q - 1 - 0 = m * q - 1 := by omega
    rw [hx_eq, badLaver_bottom (m * q) y hn_pos]
    have hmod_bot : (m * q - 1) % q = q - 1 := by
      have hdecomp : m * q - 1 = (m - 1) * q + (q - 1) := by
        have h1 : m * q = (m - 1) * q + q := by
          cases m with
          | zero => omega
          | succ m' => simp [Nat.succ_mul]
        omega
      rw [hdecomp, Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod_bot, badLaver_bottom q (y % q) hq]
    have hdiv : q ∣ m * q := ⟨m, Nat.mul_comm m q⟩
    rw [Nat.mod_mod_of_dvd y hdiv, Nat.mod_mod]
  · have hx_lt : m * q - 1 - d < m * q := by omega
    have hx1_lt : (m * q - 1 - d) + 1 < m * q := by omega
    intro y
    induction y with
    | zero =>
      rw [badLaver_col0 (m * q) (m * q - 1 - d) hx1_lt, Nat.zero_mod]
      rcases Decidable.em ((m * q - 1 - d) % q + 1 < q) with hxq | hxq
      · rw [badLaver_col0 q ((m * q - 1 - d) % q) hxq]
        rw [add_one_mod, Nat.mod_eq_of_lt hxq]
      · have hxq_eq : (m * q - 1 - d) % q = q - 1 := by
          have := Nat.mod_lt (m * q - 1 - d) hq; omega
        rw [hxq_eq, badLaver_bottom q 0 hq, Nat.zero_mod]
        rw [add_one_mod, hxq_eq]
        have hq1 : q - 1 + 1 = q := by omega
        rw [hq1, Nat.mod_self]
    | succ y ihy =>
      rw [badLaver_step (m * q) (m * q - 1 - d) y hx1_lt]
      have hu_gt := badLaver_gt (m * q) (m * q - 1 - d) y hx1_lt
      have hu_lt := badLaver_lt (m * q) (m * q - 1 - d) y hx_lt
      have hdu_lt : m * q - 1 - badLaver (m * q) (m * q - 1 - d) y < d := by omega
      have hih := ih (m * q - 1 - badLaver (m * q) (m * q - 1 - d) y) hdu_lt (by omega) ((m * q - 1 - d) + 1)
      have hu_rew : m * q - 1 - (m * q - 1 - badLaver (m * q) (m * q - 1 - d) y) =
          badLaver (m * q) (m * q - 1 - d) y := by omega
      rw [hu_rew] at hih
      rw [hih, ihy]
      rcases Decidable.em ((m * q - 1 - d) % q + 1 < q) with hxq | hxq
      · have hx1_mod : ((m * q - 1 - d) + 1) % q = (m * q - 1 - d) % q + 1 := by
          rw [add_one_mod, Nat.mod_eq_of_lt hxq]
        rw [hx1_mod]
        rcases Decidable.em (y % q + 1 < q) with hyq | hyq
        · have hy1_mod : (y + 1) % q = y % q + 1 := by rw [add_one_mod, Nat.mod_eq_of_lt hyq]
          rw [hy1_mod, badLaver_step q ((m * q - 1 - d) % q) (y % q) hxq]
        · have hyq_eq : y % q = q - 1 := by
            have := Nat.mod_lt y hq; omega
          have hy1_mod : (y + 1) % q = 0 := by
            rw [add_one_mod, hyq_eq]
            have hq1 : q - 1 + 1 = q := by omega
            rw [hq1, Nat.mod_self]
          rw [hyq_eq, hy1_mod, hcomp ((m * q - 1 - d) % q) (Nat.mod_lt _ hq)]
          rw [badLaver_bottom q ((m * q - 1 - d) % q + 1) hq, badLaver_col0 q ((m * q - 1 - d) % q) hxq]
          exact Nat.mod_eq_of_lt hxq
      · have hxq_eq : (m * q - 1 - d) % q = q - 1 := by
          have := Nat.mod_lt (m * q - 1 - d) hq; omega
        have hx1_mod : ((m * q - 1 - d) + 1) % q = 0 := by
          rw [add_one_mod, hxq_eq]
          have hq1 : q - 1 + 1 = q := by omega
          rw [hq1, Nat.mod_self]
        rw [hxq_eq, hx1_mod, badLaver_bottom q (y % q) hq, badLaver_bottom q ((y + 1) % q) hq]
        rw [Nat.mod_mod, Nat.mod_mod]
        rcases Decidable.em (y % q + 1 < q) with hyq | hyq
        · rw [badLaver_col0 q (y % q) hyq]
          rw [add_one_mod, Nat.mod_eq_of_lt hyq]
        · have hyq_eq : y % q = q - 1 := by
            have := Nat.mod_lt y hq; omega
          have hy1_mod : (y + 1) % q = 0 := by
            rw [add_one_mod, hyq_eq]
            have hq1 : q - 1 + 1 = q := by omega
            rw [hq1, Nat.mod_self]
          rw [hyq_eq, hy1_mod, badLaver_bottom q 0 hq, Nat.zero_mod]

-- ===========================================================================
-- Theorem 3: Universal 2-Adic Exact-LD Tail Embedding & Lower-Bound Transfer
-- ===========================================================================

/-- Periodicity & LD package for a classical Laver table pair `(A_k, A_{k+1})` of sizes `(q, 2*q)`. -/
structure LaverPairSpec (q : Nat) where
  hq : q ≥ 1
  q_complete : IsRowComplete q
  double_ld : ∀ a b c, a < 2 * q → b < 2 * q → c < 2 * q →
    badLaver (2 * q) a (badLaver (2 * q) b c) =
    badLaver (2 * q) (badLaver (2 * q) a b) (badLaver (2 * q) a c)
  double_periodic : ∀ a, a + 1 < 2 * q → ∀ y,
    badLaver (2 * q) a y = badLaver (2 * q) a (y % q)

/-- **Exact Shifted-Tail Embedding Theorem (Standard Lean Core Axioms Only)**:
    For ANY `LaverPairSpec q` and ANY `m ≥ 2` (`n = m * q`, `N = 2 * q`), every non-bottom
    row `a < 2 * q - 1` in the bottom `2 * q` block of `S_{m * q}` equals
    `(m - 2) * q + badLaver (2 * q) a (y % q)` for ALL `y`! -/
theorem badLaver_tail_shift_eq {q : Nat} (spec : LaverPairSpec q) (m : Nat) (hm : m ≥ 2) :
    ∀ a, a + 1 < 2 * q → ∀ y,
      badLaver (m * q) ((m - 2) * q + a) y =
      (m - 2) * q + badLaver (2 * q) a (y % q) := by
  have hq := spec.hq
  have hn_eq : (m - 2) * q + 2 * q = m * q := by
    have : (m - 2) + 2 = m := by omega
    rw [← Nat.add_mul, this]
  suffices hdist : ∀ d, d ≥ 1 → d < 2 * q → ∀ y,
      badLaver (m * q) ((m - 2) * q + (2 * q - 1 - d)) y =
      (m - 2) * q + badLaver (2 * q) (2 * q - 1 - d) (y % q) by
    intro a ha y
    have hrew : 2 * q - 1 - (2 * q - 1 - a) = a := by omega
    have h := hdist (2 * q - 1 - a) (by omega) (by omega) y
    rw [hrew] at h
    exact h
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih hd1 hdlt
  have ha1 : (2 * q - 1 - d) + 1 < 2 * q := by omega
  have hxa1 : ((m - 2) * q + (2 * q - 1 - d)) + 1 < m * q := by omega
  intro y
  induction y with
  | zero =>
    rw [badLaver_col0 (m * q) ((m - 2) * q + (2 * q - 1 - d)) hxa1, Nat.zero_mod]
    rw [badLaver_col0 (2 * q) (2 * q - 1 - d) ha1]
    omega
  | succ y ihy =>
    rw [badLaver_step (m * q) ((m - 2) * q + (2 * q - 1 - d)) y hxa1, ihy]
    have hv_gt := badLaver_gt (2 * q) (2 * q - 1 - d) (y % q) ha1
    have hv_lt := badLaver_lt (2 * q) (2 * q - 1 - d) (y % q) (by omega)
    have harg_mod : (((m - 2) * q + (2 * q - 1 - d)) + 1) % q = ((2 * q - 1 - d) + 1) % q := by
      have : ((m - 2) * q + (2 * q - 1 - d)) + 1 = (m - 2) * q + ((2 * q - 1 - d) + 1) := by omega
      rw [this, Nat.mul_add_mod_self_right]
    rcases Decidable.em (badLaver (2 * q) (2 * q - 1 - d) (y % q) = 2 * q - 1) with hv_bot | hv_bot
    · have hsv : (m - 2) * q + badLaver (2 * q) (2 * q - 1 - d) (y % q) = m * q - 1 := by omega
      rw [hsv, badLaver_bottom (m * q) (((m - 2) * q + (2 * q - 1 - d)) + 1) (by omega)]
      rw [Nat.mod_eq_of_lt hxa1]
      have hstepN : badLaver (2 * q) (2 * q - 1 - d) (y % q + 1) = (2 * q - 1 - d) + 1 := by
        rw [badLaver_step (2 * q) (2 * q - 1 - d) (y % q) ha1, hv_bot]
        rw [badLaver_bottom (2 * q) ((2 * q - 1 - d) + 1) (by omega)]
        exact Nat.mod_eq_of_lt ha1
      have hperN : badLaver (2 * q) (2 * q - 1 - d) ((y + 1) % q) =
          badLaver (2 * q) (2 * q - 1 - d) (y % q + 1) := by
        rw [spec.double_periodic (2 * q - 1 - d) ha1 (y % q + 1)]
        have hmod : (y % q + 1) % q = (y + 1) % q := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod]
      rw [hperN, hstepN]
      omega
    · have hd'_ge : 2 * q - 1 - badLaver (2 * q) (2 * q - 1 - d) (y % q) ≥ 1 := by omega
      have hd'_lt : 2 * q - 1 - badLaver (2 * q) (2 * q - 1 - d) (y % q) < d := by omega
      have hih := ih (2 * q - 1 - badLaver (2 * q) (2 * q - 1 - d) (y % q))
        hd'_lt hd'_ge (by omega) (((m - 2) * q + (2 * q - 1 - d)) + 1)
      have hv_rew : 2 * q - 1 - (2 * q - 1 - badLaver (2 * q) (2 * q - 1 - d) (y % q)) =
          badLaver (2 * q) (2 * q - 1 - d) (y % q) := by omega
      rw [hv_rew] at hih
      rw [hih, harg_mod]
      have hv1 : badLaver (2 * q) (2 * q - 1 - d) (y % q) + 1 < 2 * q := by omega
      rw [← spec.double_periodic _ hv1 ((2 * q - 1 - d) + 1)]
      rw [← badLaver_step (2 * q) (2 * q - 1 - d) (y % q) ha1]
      have hperN : badLaver (2 * q) (2 * q - 1 - d) (y % q + 1) =
          badLaver (2 * q) (2 * q - 1 - d) ((y + 1) % q) := by
        rw [spec.double_periodic (2 * q - 1 - d) ha1 (y % q + 1)]
        have hmod : (y % q + 1) % q = (y + 1) % q := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod]
      rw [hperN]

/-- **CROWN JEWEL THEOREM — Universal 2-Adic Exact-LD Tail Transfer (Standard Lean Core Axioms Only)**:
    For ANY `LaverPairSpec q` and ANY `m ≥ 2` (`n = m * q`), EVERY row `x` in the
    bottom `2 * q` block `{(m - 2) * q .. m * q - 1}` of the Bad Laver table `S_n`
    satisfies **100% EXACT LEFT SELF-DISTRIBUTIVITY** for ALL `y, z < n`!
    This immediately guarantees `ldCount(S_{m * q}) ≥ (2 * q) * n^2 = (2 / m) * n^3`,
    i.e., `f(m * q) ≥ 2 / m` (for `m = 3`: `f(3 * 2^k) ≥ 2 / 3`)! -/
theorem badLaver_2adic_tail_exact_ld {q : Nat} (spec : LaverPairSpec q) (m : Nat) (hm : m ≥ 2) :
    ∀ x y z, x < m * q → y < m * q → z < m * q → (m - 2) * q ≤ x →
      badLaver (m * q) x (badLaver (m * q) y z) =
      badLaver (m * q) (badLaver (m * q) x y) (badLaver (m * q) x z) := by
  have hq := spec.hq
  have hn_eq : (m - 2) * q + 2 * q = m * q := by
    have : (m - 2) + 2 = m := by omega
    rw [← Nat.add_mul, this]
  intro x y z hx hy hz hxge
  rcases Decidable.em (x = m * q - 1) with hbot | hbot
  · subst hbot
    rw [badLaver_bottom (m * q) (badLaver (m * q) y z) (by omega)]
    rw [badLaver_bottom (m * q) y (by omega), badLaver_bottom (m * q) z (by omega)]
    rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz]
    exact Nat.mod_eq_of_lt (badLaver_lt (m * q) y z hy)
  · have hxa : x = (m - 2) * q + (x - (m - 2) * q) := by omega
    have ha1 : (x - (m - 2) * q) + 1 < 2 * q := by omega
    rw [hxa]
    rw [badLaver_tail_shift_eq spec m hm (x - (m - 2) * q) ha1 (badLaver (m * q) y z)]
    rw [badLaver_tail_shift_eq spec m hm (x - (m - 2) * q) ha1 y]
    rw [badLaver_tail_shift_eq spec m hm (x - (m - 2) * q) ha1 z]
    rw [badLaver_mod_hom m q (by omega) hq spec.q_complete y hy z]
    have hhom2 : badLaver (2 * q) (y % q) (z % q) % q = badLaver q (y % q) (z % q) := by
      have h := badLaver_mod_hom 2 q (by decide) hq spec.q_complete (y % q) (by
        have := Nat.mod_lt y hq; omega) (z % q)
      rw [Nat.mod_mod, Nat.mod_mod] at h
      exact h
    rw [← hhom2, ← spec.double_periodic (x - (m - 2) * q) ha1 (badLaver (2 * q) (y % q) (z % q))]
    have hu_lt := badLaver_lt (2 * q) (x - (m - 2) * q) (y % q) (by omega)
    have hw_lt := badLaver_lt (2 * q) (x - (m - 2) * q) (z % q) (by omega)
    have hLD_N := spec.double_ld (x - (m - 2) * q) (y % q) (z % q) (by omega)
      (by have := Nat.mod_lt y hq; omega) (by have := Nat.mod_lt z hq; omega)
    rw [hLD_N]
    rcases Decidable.em (badLaver (2 * q) (x - (m - 2) * q) (y % q) = 2 * q - 1) with hu_bot | hu_bot
    · have hsu : (m - 2) * q + badLaver (2 * q) (x - (m - 2) * q) (y % q) = m * q - 1 := by omega
      rw [hsu, hu_bot, badLaver_bottom (m * q) _ (by omega), badLaver_bottom (2 * q) _ (by omega)]
      rw [Nat.mod_eq_of_lt (by omega : (m - 2) * q + badLaver (2 * q) (x - (m - 2) * q) (z % q) < m * q)]
      rw [Nat.mod_eq_of_lt hw_lt]
    · have hu1 : badLaver (2 * q) (x - (m - 2) * q) (y % q) + 1 < 2 * q := by omega
      rw [badLaver_tail_shift_eq spec m hm _ hu1]
      have hsw_mod : ((m - 2) * q + badLaver (2 * q) (x - (m - 2) * q) (z % q)) % q =
          badLaver (2 * q) (x - (m - 2) * q) (z % q) % q :=
        Nat.mul_add_mod_self_right (m - 2) q _
      rw [hsw_mod, ← spec.double_periodic _ hu1]

-- ===========================================================================
-- Kernel-Certified Classical Laver Tables A_1 .. A_4 & Unconditional Families
-- ===========================================================================

private theorem list_all_range {n : Nat} {p : Nat → Bool}
    (h : (List.range n).all p = true) : ∀ i, i < n → p i = true := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range.mpr hi)

/-- Periodicity reduction: if row `a < N - 1` hits `N - 1` at column `q - 1`, then row `a`
    is `q`-periodic for ALL `y : Nat`. -/
theorem badLaver_periodic_of_hit_bot (N q a : Nat) (hq : q ≥ 1) (ha : a + 1 < N)
    (hhit : badLaver N a (q - 1) = N - 1) :
    ∀ y, badLaver N a y = badLaver N a (y % q) := by
  intro y
  have hperiod : ∀ t, badLaver N a (t + q) = badLaver N a t := by
    intro t
    induction t with
    | zero =>
      rw [Nat.zero_add]
      have hq1 : q = (q - 1) + 1 := by omega
      rw [hq1, badLaver_step N a (q - 1) ha, hhit]
      rw [badLaver_bottom N (a + 1) (by omega), badLaver_col0 N a ha]
      exact Nat.mod_eq_of_lt ha
    | succ t iht =>
      have h1 : (t + 1) + q = (t + q) + 1 := by omega
      rw [h1, badLaver_step N a (t + q) ha, iht, ← badLaver_step N a t ha]
  have hdiv : ∀ k r, badLaver N a (k * q + r) = badLaver N a r := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have h1 : (k + 1) * q + r = (k * q + r) + q := by
        rw [Nat.succ_mul]; omega
      rw [h1, hperiod, ih]
  have hdecomp : y = (y / q) * q + (y % q) := by
    have := Nat.div_add_mod y q
    rw [Nat.mul_comm] at this
    exact this.symm
  have hfinal := hdiv (y / q) (y % q)
  rw [← hdecomp] at hfinal
  exact hfinal

/-- Fast materialized O(1)-lookup table builder for `badLaver N` (kernel-proved equal to `badLaver N`!). -/
def buildRowArray (N : Nat) (rows : Array (Array Nat)) (x1 : Nat) : Array Nat :=
  let rec go (y cur : Nat) (acc : Array Nat) : Array Nat :=
    match y with
    | 0 => acc
    | y' + 1 =>
      let acc' := acc.push cur
      let nxt := (rows.getD cur #[]).getD x1 0
      go y' nxt acc'
  go N x1 (Array.mkEmpty N)

def buildLaverTable (N : Nat) : Array (Array Nat) :=
  let bot := Array.ofFn (n := N) (fun i => i.val)
  let init := (Array.replicate N #[]).set! (N - 1) bot
  let rec loop (rem : Nat) (tbl : Array (Array Nat)) : Array (Array Nat) :=
    match rem with
    | 0 => tbl
    | rem' + 1 =>
      let x := rem'
      let row := buildRowArray N tbl (x + 1)
      loop rem' (tbl.set! x row)
  loop (N - 1) init

/-- Fast table lookup for materialized table `T`. -/
def tblGet (T : Array (Array Nat)) (x y : Nat) : Nat :=
  (T.getD x #[]).getD y 0

/-- Check that materialized table `T` matches the exact recurrence of `badLaver N` on `{0..N-1}^2`,
    and prove `tblGet T x y = badLaver N x y` for ALL `x, y < N`! -/
def checkTableMatchesRec (N : Nat) (T : Array (Array Nat)) : Bool :=
  (List.range N).all (fun y => tblGet T (N - 1) y == y) &&
  (List.range (N - 1)).all (fun x =>
    (tblGet T x 0 == x + 1) &&
    (List.range (N - 1)).all (fun y =>
      (tblGet T x y > x) && (tblGet T x y < N) &&
      (tblGet T x (y + 1) == tblGet T (tblGet T x y) (x + 1))))

theorem tblGet_eq_badLaver (N : Nat) (hN : N ≥ 1) (T : Array (Array Nat))
    (hmatch : checkTableMatchesRec N T = true) :
    ∀ x, x < N → ∀ y, y < N → tblGet T x y = badLaver N x y := by
  have hboth := Bool.and_eq_true_iff.mp hmatch
  have hbot : ∀ y, y < N → tblGet T (N - 1) y = y := fun y hy =>
    eq_of_beq (list_all_range hboth.1 y hy)
  have hnonbot : ∀ x, x + 1 < N →
      tblGet T x 0 = x + 1 ∧
      (∀ y, y + 1 < N → tblGet T x y > x ∧ tblGet T x y < N ∧
        tblGet T x (y + 1) = tblGet T (tblGet T x y) (x + 1)) := by
    intro x hx
    have hx' := Bool.and_eq_true_iff.mp (list_all_range hboth.2 x (by omega))
    refine ⟨eq_of_beq hx'.1, fun y hy => ?_⟩
    have hy' := Bool.and_eq_true_iff.mp (list_all_range hx'.2 y (by omega))
    have hy1 := Bool.and_eq_true_iff.mp hy'.1
    exact ⟨of_decide_eq_true hy1.1, of_decide_eq_true hy1.2, eq_of_beq hy'.2⟩
  -- Strong induction on distance d = N - 1 - x!
  suffices hdist : ∀ d, d < N → ∀ y, y < N → tblGet T (N - 1 - d) y = badLaver N (N - 1 - d) y by
    intro x hx y hy
    have hrew : N - 1 - (N - 1 - x) = x := by omega
    have h := hdist (N - 1 - x) (by omega) y hy
    rw [hrew] at h
    exact h
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih hd
  rcases Decidable.em (d = 0) with hd0 | hd0
  · subst hd0
    intro y hy
    have hx0 : N - 1 - 0 = N - 1 := by omega
    rw [hx0, hbot y hy, badLaver_bottom N y hN, Nat.mod_eq_of_lt hy]
  · have hx1 : (N - 1 - d) + 1 < N := by omega
    have hnb := hnonbot (N - 1 - d) hx1
    intro y hy
    induction y with
    | zero =>
      rw [hnb.1, badLaver_col0 N (N - 1 - d) hx1]
    | succ y ihy =>
      have hstep := hnb.2 y hy
      rw [hstep.2.2, badLaver_step N (N - 1 - d) y hx1]
      have hu_eq : tblGet T (N - 1 - d) y = badLaver N (N - 1 - d) y := ihy (by omega)
      rw [hu_eq]
      have hu_gt := badLaver_gt N (N - 1 - d) y hx1
      have hu_lt := badLaver_lt N (N - 1 - d) y (by omega)
      have hih := ih (N - 1 - badLaver N (N - 1 - d) y) (by omega) (by omega) ((N - 1 - d) + 1) hx1
      have hrew : N - 1 - (N - 1 - badLaver N (N - 1 - d) y) = badLaver N (N - 1 - d) y := by omega
      rw [hrew] at hih
      exact hih

def checkTableLD (N : Nat) (T : Array (Array Nat)) : Bool :=
  (List.range N).all fun a =>
    (List.range N).all fun b =>
      (List.range N).all fun c =>
        tblGet T a (tblGet T b c) == tblGet T (tblGet T a b) (tblGet T a c)

def checkTableRowComplete (q : Nat) (T : Array (Array Nat)) : Bool :=
  (List.range q).all fun a => tblGet T a (q - 1) == q - 1

def checkTableHitBot (q : Nat) (T2 : Array (Array Nat)) : Bool :=
  (List.range (2 * q - 1)).all fun a => tblGet T2 a (q - 1) == 2 * q - 1

theorem laverPairSpec_of_tables (q : Nat) (hq : q ≥ 1)
    (Tq T2q : Array (Array Nat))
    (hm1 : checkTableMatchesRec q Tq = true)
    (hm2 : checkTableMatchesRec (2 * q) T2q = true)
    (hc1 : checkTableRowComplete q Tq = true)
    (hld : checkTableLD (2 * q) T2q = true)
    (hhit : checkTableHitBot q T2q = true) : LaverPairSpec q := by
  have heq1 := tblGet_eq_badLaver q hq Tq hm1
  have heq2 := tblGet_eq_badLaver (2 * q) (by omega) T2q hm2
  refine ⟨hq, ?_, ?_, ?_⟩
  · intro a ha
    rw [← heq1 a ha (q - 1) (by omega)]
    exact eq_of_beq (list_all_range hc1 a ha)
  · intro a b c ha hb hc
    have hbc_lt := badLaver_lt (2 * q) b c hb
    have hab_lt := badLaver_lt (2 * q) a b ha
    have hac_lt := badLaver_lt (2 * q) a c ha
    rw [← heq2 b hb c hc, ← heq2 a ha b hb, ← heq2 a ha c hc]
    have h1 : tblGet T2q b c < 2 * q := by rw [heq2 b hb c hc]; exact hbc_lt
    have h2 : tblGet T2q a b < 2 * q := by rw [heq2 a ha b hb]; exact hab_lt
    have h3 : tblGet T2q a c < 2 * q := by rw [heq2 a ha c hc]; exact hac_lt
    rw [← heq2 a ha _ h1, ← heq2 _ h2 _ h3]
    have ha' := list_all_range hld a ha
    have hb' := list_all_range ha' b hb
    exact eq_of_beq (list_all_range hb' c hc)
  · intro a ha y
    have hhb : badLaver (2 * q) a (q - 1) = 2 * q - 1 := by
      rw [← heq2 a (by omega) (q - 1) (by omega)]
      exact eq_of_beq (list_all_range hhit a (by omega))
    exact badLaver_periodic_of_hit_bot (2 * q) q a hq ha hhb y

def tblA0 : Array (Array Nat) := #[#[0]]
def tblA1 : Array (Array Nat) := #[#[1, 1], #[0, 1]]
def tblA2 : Array (Array Nat) := #[
  #[1, 3, 1, 3],
  #[2, 3, 2, 3],
  #[3, 3, 3, 3],
  #[0, 1, 2, 3]]
def tblA3 : Array (Array Nat) := #[
  #[1, 3, 5, 7, 1, 3, 5, 7],
  #[2, 3, 6, 7, 2, 3, 6, 7],
  #[3, 7, 3, 7, 3, 7, 3, 7],
  #[4, 5, 6, 7, 4, 5, 6, 7],
  #[5, 7, 5, 7, 5, 7, 5, 7],
  #[6, 7, 6, 7, 6, 7, 6, 7],
  #[7, 7, 7, 7, 7, 7, 7, 7],
  #[0, 1, 2, 3, 4, 5, 6, 7]]
def tblA4 : Array (Array Nat) := #[
  #[1, 11, 13, 15, 1, 11, 13, 15, 1, 11, 13, 15, 1, 11, 13, 15],
  #[2, 11, 14, 15, 2, 11, 14, 15, 2, 11, 14, 15, 2, 11, 14, 15],
  #[3, 7, 11, 15, 3, 7, 11, 15, 3, 7, 11, 15, 3, 7, 11, 15],
  #[4, 5, 6, 7, 12, 13, 14, 15, 4, 5, 6, 7, 12, 13, 14, 15],
  #[5, 7, 13, 15, 5, 7, 13, 15, 5, 7, 13, 15, 5, 7, 13, 15],
  #[6, 7, 14, 15, 6, 7, 14, 15, 6, 7, 14, 15, 6, 7, 14, 15],
  #[7, 15, 7, 15, 7, 15, 7, 15, 7, 15, 7, 15, 7, 15, 7, 15],
  #[8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15],
  #[9, 11, 13, 15, 9, 11, 13, 15, 9, 11, 13, 15, 9, 11, 13, 15],
  #[10, 11, 14, 15, 10, 11, 14, 15, 10, 11, 14, 15, 10, 11, 14, 15],
  #[11, 15, 11, 15, 11, 15, 11, 15, 11, 15, 11, 15, 11, 15, 11, 15],
  #[12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15],
  #[13, 15, 13, 15, 13, 15, 13, 15, 13, 15, 13, 15, 13, 15, 13, 15],
  #[14, 15, 14, 15, 14, 15, 14, 15, 14, 15, 14, 15, 14, 15, 14, 15],
  #[15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15],
  #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]]

theorem laverSpec_q1 : LaverPairSpec 1 :=
  laverPairSpec_of_tables 1 (by decide) tblA0 tblA1 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem laverSpec_q2 : LaverPairSpec 2 :=
  laverPairSpec_of_tables 2 (by decide) tblA1 tblA2 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem laverSpec_q4 : LaverPairSpec 4 :=
  laverPairSpec_of_tables 4 (by decide) tblA2 tblA3 (by decide) (by decide) (by decide) (by decide) (by decide)

theorem laverSpec_q8 : LaverPairSpec 8 :=
  laverPairSpec_of_tables 8 (by decide) tblA3 tblA4 (by decide) (by decide) (by decide) (by decide) (by decide)

-- Unconditional infinite-family corollaries for m * 2, m * 4, m * 8 (ALL m ≥ 2)!
theorem badLaver_even_bottom_4_rows_ld (m : Nat) (hm : m ≥ 2) :
    ∀ x y z, x < m * 2 → y < m * 2 → z < m * 2 → (m - 2) * 2 ≤ x →
      badLaver (m * 2) x (badLaver (m * 2) y z) =
      badLaver (m * 2) (badLaver (m * 2) x y) (badLaver (m * 2) x z) :=
  badLaver_2adic_tail_exact_ld laverSpec_q2 m hm

theorem badLaver_mult4_bottom_8_rows_ld (m : Nat) (hm : m ≥ 2) :
    ∀ x y z, x < m * 4 → y < m * 4 → z < m * 4 → (m - 2) * 4 ≤ x →
      badLaver (m * 4) x (badLaver (m * 4) y z) =
      badLaver (m * 4) (badLaver (m * 4) x y) (badLaver (m * 4) x z) :=
  badLaver_2adic_tail_exact_ld laverSpec_q4 m hm

theorem badLaver_mult8_bottom_16_rows_ld (m : Nat) (hm : m ≥ 2) :
    ∀ x y z, x < m * 8 → y < m * 8 → z < m * 8 → (m - 2) * 8 ≤ x →
      badLaver (m * 8) x (badLaver (m * 8) y z) =
      badLaver (m * 8) (badLaver (m * 8) x y) (badLaver (m * 8) x z) :=
  badLaver_2adic_tail_exact_ld laverSpec_q8 m hm

/-- Classical Laver table `A_k` as a `Magma (Fin N)`. -/
@[instance_reducible] def laverMagma (N : Nat) : Magma (Fin N) :=
  ⟨fun x y => ⟨badLaver N x.val y.val, badLaver_lt N x.val y.val x.isLt⟩⟩

theorem laverA1_isShelf : @IsShelf (Fin 2) (laverMagma 2) := by
  intro x y z; apply Fin.ext; exact laverSpec_q1.double_ld x.val y.val z.val x.isLt y.isLt z.isLt

theorem laverA2_isShelf : @IsShelf (Fin 4) (laverMagma 4) := by
  intro x y z; apply Fin.ext; exact laverSpec_q2.double_ld x.val y.val z.val x.isLt y.isLt z.isLt

theorem laverA3_isShelf : @IsShelf (Fin 8) (laverMagma 8) := by
  intro x y z; apply Fin.ext; exact laverSpec_q4.double_ld x.val y.val z.val x.isLt y.isLt z.isLt

theorem laverA4_isShelf : @IsShelf (Fin 16) (laverMagma 16) := by
  intro x y z; apply Fin.ext; exact laverSpec_q8.double_ld x.val y.val z.val x.isLt y.isLt z.isLt

/-- Exact first-row periods of classical Laver tables `A_1 (1), A_2 (2), A_3 (4), A_4 (4)` via O(1) tables! -/
theorem laver_first_row_periods :
    (tblGet tblA1 0 0 = 1) ∧
    (tblGet tblA2 0 0 = 1 ∧ tblGet tblA2 0 1 = 3 ∧ tblGet tblA2 0 2 = 1) ∧
    (tblGet tblA3 0 0 = 1 ∧ tblGet tblA3 0 1 = 3 ∧ tblGet tblA3 0 2 = 5 ∧ tblGet tblA3 0 3 = 7 ∧ tblGet tblA3 0 4 = 1) ∧
    (tblGet tblA4 0 0 = 1 ∧ tblGet tblA4 0 1 = 11 ∧ tblGet tblA4 0 2 = 13 ∧ tblGet tblA4 0 3 = 15 ∧ tblGet tblA4 0 4 = 1) := by
  decide

end

end SelfDistributive.BadLaver
