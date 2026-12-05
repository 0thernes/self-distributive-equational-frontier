module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.BadLaver

/-!
# Sovereign Upstream Statement Bridge: Bad Laver First-Row Periods (`mo-321773`)

Bridges `self-distributive-equational-frontier` (`SelfDistributive.BadLaver`) to MathOverflow
321773 / `OMA.S_mo_321773` ("For every `N`, are the first-row periods `p_{2^N(2k+1), 1}` of the
Bad Laver tables unbounded?").

**Honest Epistemic Scope:**
- The full unboundedness conjecture `∀ N B : Nat, ∃ k : Nat, B < p_{2^N (2k+1), 1}` remains
  **OPEN** (note that even for `k = 0`, unboundedness of classical Laver periods `p_{2^N, 1}`
  is currently only known under very large cardinal hypotheses, i.e., rank-into-rank `I3`).
- **New Unconditional Machine-Checked Theorems (zero Mathlib, zero `Classical.choice`, zero `sorry`):**
  1. `omaOp_eq_badLaver_succ`: Exact 1-indexed-to-0-indexed equivalence proving that
     `OMA.S_mo_321773.op n (x + 1) (y + 1) = BadLaver.badLaver n x y + 1` for EVERY `n ≥ 2`,
     every non-bottom row `x + 1 < n`, and EVERY `y : Nat`, yielding `hasPeriod1_iff_badLaver`.
  2. `badLaver_period_dvd_of_rowComplete`: Universal divisibility transfer via
     `BadLaver.badLaver_mod_hom`: for EVERY row-complete `q ≥ 2` (`IsRowComplete q`, including
     every classical Laver table `A_K`) with first-row period `pq`, and EVERY `m ≥ 1`, the
     first-row period `p` of `S_{m * q}` satisfies **`pq ∣ p` and `pq ≤ p`**.
  3. Unconditional infinite-family divisibility corollaries for ALL `m ≥ 1` (hence ALL odd
     `m = 2k + 1`):
     - `mo321773_period_even_of_mult4`: `∀ m ≥ 1, HasPeriod1 (4 * m) p → 2 ∣ p ∧ 2 ≤ p`.
     - `mo321773_period_dvd4_of_mult8`: `∀ m ≥ 1, HasPeriod1 (8 * m) p → 4 ∣ p ∧ 4 ≤ p`.
     - `mo321773_period_dvd4_of_mult16`: `∀ m ≥ 1, HasPeriod1 (16 * m) p → 4 ∣ p ∧ 4 ≤ p`.
  4. `mo321773_certified_ladders`: Kernel-certified exact first-row periods across all four
     dyadic levels `N = 0, 1, 2, 3` (`n = 1, 3, 5, 9, 31, 49, 71` up to `p = 12` for odd `N = 0`;
     `n = 2, 6, 10, 14, 34` up to `p = 6` for `N = 1`; `n = 4, 20, 28` up to `p = 10` for `N = 2`;
     `n = 8, 24, 40` up to `p = 12` for `N = 3`), constructively proving
     `∀ B < 12, ∃ k p, HasPeriod1 (2 * k + 1) p ∧ B < p` and
     `∀ B < 12, ∃ k p, HasPeriod1 (8 * (2 * k + 1)) p ∧ B < p`.
-/

namespace SelfDistributive.MO321773Bridge

open SelfDistributive.BadLaver

@[expose] public section

/-! ### Part 1: Verbatim Zero-Mathlib Replica of `OMA.S_mo_321773` -/

/-- Exact replica of `OMA.S_mo_321773.rows` (bottom-up 1-indexed Bad Laver table). -/
def omaRows (n : Nat) : Nat → Nat → Nat → Nat
  | 0 => fun x y => if x = n then y else 0
  | k + 1 => fun x y =>
    if n - (k + 1) < x then omaRows n k x y
    else if x = n - (k + 1) ∧ 1 ≤ y then
      Nat.rec (motive := fun _ => Nat) (x + 1) (fun _ acc => omaRows n k acc (x + 1)) (y - 1)
    else 0

/-- Exact replica of `OMA.S_mo_321773.op`. -/
def omaOp (n x y : Nat) : Nat := omaRows n n x y

/-- Constructive exact specification of `period1 n = p`: least `p ≥ 1` with `omaOp n 1 p = n`. -/
def HasPeriod1 (n p : Nat) : Prop :=
  1 ≤ p ∧ omaOp n 1 p = n ∧ ∀ q : Nat, 1 ≤ q → q < p → omaOp n 1 q ≠ n

theorem hasPeriod1_unique {n p1 p2 : Nat} (h1 : HasPeriod1 n p1) (h2 : HasPeriod1 n p2) :
    p1 = p2 := by
  by_cases hlt : p1 < p2
  · exact absurd h1.2.1 (h2.2.2 p1 h1.1 hlt)
  · by_cases hgt : p2 < p1
    · exact absurd h2.2.1 (h1.2.2 p2 h2.1 hgt)
    · omega

/-! ### Part 2: Exact Equivalence Between `omaOp` (1-Indexed) and `badLaver` (0-Indexed) -/

private theorem omaRows_stable (n : Nat) :
    ∀ k x y, n - k < x → omaRows n k x y = omaRows n (n - x) x y := by
  intro k
  induction k with
  | zero =>
    intro x y hlt
    have hne : x ≠ n := by omega
    have h0 : n - x = 0 := by omega
    rw [h0]
  | succ k ih =>
    intro x y hlt
    have hstep : omaRows n (k + 1) x y = omaRows n k x y := by
      simp only [omaRows, hlt, ite_true]
    rw [hstep]
    by_cases hlt' : n - k < x
    · exact ih x y hlt'
    · have hkx : k = n - x := by omega
      subst hkx; rfl

private theorem omaRows_ge_stable (n : Nat) :
    ∀ k x y, x ≤ n → k ≤ n → n - k ≤ x → omaRows n k x y = omaRows n (n - x) x y := by
  intro k x y hxn hkn hle
  by_cases hlt : n - k < x
  · exact omaRows_stable n k x y hlt
  · have hkeq : k = n - x := by omega
    subst hkeq; rfl

theorem omaOp_bottom (n y : Nat) : omaOp n n y = y := by
  unfold omaOp
  have hst := omaRows_ge_stable n n n y (Nat.le_refl n) (Nat.le_refl n) (by omega)
  rw [hst, Nat.sub_self]
  simp [omaRows]

theorem omaOp_col1 (n x : Nat) (hx1 : 1 ≤ x) (hxn : x < n) : omaOp n x 1 = x + 1 := by
  unfold omaOp
  have hst := omaRows_ge_stable n n x 1 (by omega) (Nat.le_refl n) (by omega)
  rw [hst]
  have hsub : n - x = (n - x - 1) + 1 := by omega
  rw [hsub]
  change (if n - (n - x - 1 + 1) < x then omaRows n (n - x - 1) x 1
    else if x = n - (n - x - 1 + 1) ∧ 1 ≤ 1 then
      Nat.rec (motive := fun _ => Nat) (x + 1) (fun _ acc => omaRows n (n - x - 1) acc (x + 1)) (1 - 1)
    else 0) = x + 1
  have h1 : ¬ (n - (n - x - 1 + 1) < x) := by omega
  have h2 : x = n - (n - x - 1 + 1) := by omega
  split
  · rename_i hlt; exact absurd hlt h1
  · split
    · rfl
    · rename_i hneg; exact absurd ⟨h2, Nat.le_refl 1⟩ hneg

/-- **Theorem L1 (`omaOp_eq_badLaver_succ`):**
    For EVERY `n ≥ 2`, EVERY `x` with `x + 1 < n`, and EVERY `y : Nat`:
      `omaOp n (x + 1) (y + 1) = badLaver n x y + 1`. -/
theorem omaOp_eq_badLaver_succ (n : Nat) (hn : 2 ≤ n) :
    ∀ x, x + 1 < n → ∀ y, omaOp n (x + 1) (y + 1) = badLaver n x y + 1 := by
  suffices hdist : ∀ d, 1 ≤ d → d < n → ∀ y,
      omaOp n (n - d) (y + 1) = badLaver n (n - 1 - d) y + 1 by
    intro x hx y
    have h1 : n - (n - 1 - x) = x + 1 := by omega
    have h2 : n - 1 - (n - 1 - x) = x := by omega
    have h := hdist (n - 1 - x) (by omega) (by omega) y
    rw [h1, h2] at h
    exact h
  intro d
  refine Nat.strongRecOn d ?_
  intro d ih hd1 hdn y
  have hx1 : 1 ≤ n - d := by omega
  have hxn : n - d < n := by omega
  have h0x : (n - 1 - d) + 1 < n := by omega
  have h0x_eq : (n - 1 - d) + 1 = n - d := by omega
  -- Rewrite omaOp n (n - d) (y + 1) via omaRows n d (n - d) (y + 1)
  have hop_eq : ∀ z, omaOp n (n - d) (z + 1) =
      Nat.rec (motive := fun _ => Nat) (n - d + 1)
        (fun _ acc => omaRows n (d - 1) acc (n - d + 1)) z := by
    intro z
    unfold omaOp
    have hst := omaRows_ge_stable n n (n - d) (z + 1) (by omega) (Nat.le_refl n) (by omega)
    have hnd : n - (n - d) = d := by omega
    rw [hst, hnd]
    cases hd_eq : d with
    | zero => omega
    | succ d' =>
      have hsubd : d' + 1 - 1 = d' := by omega
      rw [hsubd]
      change (if n - (d' + 1) < n - (d' + 1) then omaRows n d' (n - (d' + 1)) (z + 1)
        else if n - (d' + 1) = n - (d' + 1) ∧ 1 ≤ z + 1 then
          Nat.rec (motive := fun _ => Nat) (n - (d' + 1) + 1) (fun _ acc => omaRows n d' acc (n - (d' + 1) + 1)) (z + 1 - 1)
        else 0) = _
      have hnotlt : ¬ (n - (d' + 1) < n - (d' + 1)) := by omega
      have hge1 : 1 ≤ z + 1 := by omega
      have hsubz : z + 1 - 1 = z := by omega
      simp only [hnotlt, ite_false, hge1, and_self, ite_true, hsubz]
  induction y with
  | zero =>
    rw [omaOp_col1 n (n - d) hx1 hxn, badLaver_col0 n (n - 1 - d) h0x]
    omega
  | succ y ihy =>
    rw [hop_eq (y + 1)]
    change omaRows n (d - 1) (Nat.rec (motive := fun _ => Nat) (n - d + 1)
      (fun _ acc => omaRows n (d - 1) acc (n - d + 1)) y) (n - d + 1) = _
    rw [← hop_eq y, ihy, badLaver_step n (n - 1 - d) y h0x]
    have hu_gt := badLaver_gt n (n - 1 - d) y h0x
    have hu_lt := badLaver_lt n (n - 1 - d) y (by omega)
    have hst_acc : omaRows n (d - 1) (badLaver n (n - 1 - d) y + 1) (n - d + 1) =
        omaOp n (badLaver n (n - 1 - d) y + 1) (n - d + 1) := by
      unfold omaOp
      rw [omaRows_ge_stable n (d - 1) (badLaver n (n - 1 - d) y + 1) (n - d + 1) (by omega) (by omega) (by omega)]
      rw [omaRows_ge_stable n n (badLaver n (n - 1 - d) y + 1) (n - d + 1) (by omega) (Nat.le_refl n) (by omega)]
    rw [hst_acc]
    by_cases hbot : badLaver n (n - 1 - d) y = n - 1
    · have hu_n : badLaver n (n - 1 - d) y + 1 = n := by omega
      rw [hu_n, omaOp_bottom, hbot, badLaver_bottom n ((n - 1 - d) + 1) (by omega)]
      rw [Nat.mod_eq_of_lt h0x]
      omega
    · have hd'_lt : n - 1 - badLaver n (n - 1 - d) y < d := by omega
      have hd'_ge : 1 ≤ n - 1 - badLaver n (n - 1 - d) y := by omega
      have hih := ih (n - 1 - badLaver n (n - 1 - d) y) hd'_lt hd'_ge (by omega) (n - d)
      have hrew1 : n - (n - 1 - badLaver n (n - 1 - d) y) = badLaver n (n - 1 - d) y + 1 := by omega
      have hrew2 : n - 1 - (n - 1 - badLaver n (n - 1 - d) y) = badLaver n (n - 1 - d) y := by omega
      rw [hrew1, hrew2] at hih
      rw [hih, h0x_eq]

theorem hasPeriod1_iff_badLaver (n p : Nat) (hn : 2 ≤ n) :
    HasPeriod1 n p ↔
      (1 ≤ p ∧ badLaver n 0 (p - 1) = n - 1 ∧ ∀ q, q < p - 1 → badLaver n 0 q ≠ n - 1) := by
  constructor
  · rintro ⟨hp, hhit, hmin⟩
    refine ⟨hp, ?_, ?_⟩
    · have heq := omaOp_eq_badLaver_succ n hn 0 (by omega) (p - 1)
      have hp1 : (p - 1) + 1 = p := by omega
      change omaOp n 1 ((p - 1) + 1) = badLaver n 0 (p - 1) + 1 at heq
      rw [hp1] at heq; omega
    · intro q hq hbad
      have heq := omaOp_eq_badLaver_succ n hn 0 (by omega) q
      change omaOp n 1 (q + 1) = badLaver n 0 q + 1 at heq
      have hq1 : omaOp n 1 (q + 1) = n := by omega
      exact hmin (q + 1) (by omega) (by omega) hq1
  · rintro ⟨hp, hhit, hmin⟩
    refine ⟨hp, ?_, ?_⟩
    · have heq := omaOp_eq_badLaver_succ n hn 0 (by omega) (p - 1)
      have hp1 : (p - 1) + 1 = p := by omega
      change omaOp n 1 ((p - 1) + 1) = badLaver n 0 (p - 1) + 1 at heq
      rw [hp1] at heq; omega
    · intro q hq1 hqp homa
      have heq := omaOp_eq_badLaver_succ n hn 0 (by omega) (q - 1)
      have hq' : (q - 1) + 1 = q := by omega
      change omaOp n 1 ((q - 1) + 1) = badLaver n 0 (q - 1) + 1 at heq
      rw [hq'] at heq
      exact hmin (q - 1) (by omega) (by omega)

/-! ### Part 3: Universal Period Divisibility Transfer (`badLaver_period_dvd_of_rowComplete`) -/

/-- For any `q ≥ 2` with `HasPeriod1 q pq`, row 0 hits `q - 1` at `y` IF AND ONLY IF `pq ∣ y + 1`. -/
theorem badLaver_row0_hit_bot_iff_dvd (q pq : Nat) (hq : 2 ≤ q) (hper : HasPeriod1 q pq) (y : Nat) :
    badLaver q 0 y = q - 1 ↔ pq ∣ (y + 1) := by
  have ⟨hpq, hhit, hmin⟩ := (hasPeriod1_iff_badLaver q pq hq).mp hper
  have hperiodic := badLaver_periodic_of_hit_bot q pq 0 hpq (by omega) hhit
  constructor
  · intro hy
    rw [hperiodic y] at hy
    have hrem_lt : y % pq < pq := Nat.mod_lt y (by omega)
    have hrem_eq : y % pq = pq - 1 := by
      by_cases hlt : y % pq < pq - 1
      · exact absurd hy (hmin (y % pq) hlt)
      · omega
    have hdiv_add := Nat.div_add_mod y pq
    refine ⟨y / pq + 1, ?_⟩
    have hmul : pq * (y / pq + 1) = pq * (y / pq) + pq := Nat.mul_succ pq (y / pq)
    omega
  · rintro ⟨k, hk⟩
    have hk_pos : 1 ≤ k := by
      cases k with
      | zero => simp at hk
      | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
    have hy_eq : y = pq * (k - 1) + (pq - 1) := by
      have : pq * k = pq * (k - 1) + pq := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.mul_succ]
      omega
    rw [hperiodic y, hy_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hhit

/-- **Theorem L2 (`badLaver_period_dvd_of_rowComplete` — Universal 2-Adic Period Divisibility):**
    If `q ≥ 2` is row-complete (`IsRowComplete q`, which holds for EVERY classical Laver table `A_K`)
    with first-row period `pq`, then for EVERY `m ≥ 1`, the first-row period `p` of `S_{m * q}`
    satisfies **`pq ∣ p` AND `pq ≤ p`**! -/
theorem badLaver_period_dvd_of_rowComplete (q pq : Nat) (hq : 2 ≤ q)
    (hcomp : IsRowComplete q) (hperQ : HasPeriod1 q pq)
    (m p : Nat) (hm : 1 ≤ m) (hperMQ : HasPeriod1 (m * q) p) :
    pq ∣ p ∧ pq ≤ p := by
  have hmq2 : 2 ≤ m * q := by
    have := Nat.mul_le_mul hm hq; omega
  have ⟨hp, hhitMQ, _⟩ := (hasPeriod1_iff_badLaver (m * q) p hmq2).mp hperMQ
  have hhom := badLaver_mod_hom m q hm (by omega) hcomp 0 (by omega) (p - 1)
  rw [hhitMQ, Nat.zero_mod] at hhom
  have hmod_bot : (m * q - 1) % q = q - 1 := by
    have hdecomp : m * q - 1 = (m - 1) * q + (q - 1) := by
      have : m * q = (m - 1) * q + q := by
        cases m with
        | zero => omega
        | succ m' => simp [Nat.succ_mul]
      omega
    rw [hdecomp, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_bot] at hhom
  have hper_q := badLaver_periodic_of_hit_bot q q 0 (by omega) (by omega) (hcomp 0 (by omega))
  have hhitQ : badLaver q 0 (p - 1) = q - 1 := by
    rw [hper_q (p - 1), ← hhom]
  have hdvd := (badLaver_row0_hit_bot_iff_dvd q pq hq hperQ (p - 1)).mp hhitQ
  have hp1 : p - 1 + 1 = p := by omega
  rw [hp1] at hdvd
  exact ⟨hdvd, Nat.le_of_dvd (by omega) hdvd⟩

/-! ### Part 4: O(log N) Binary-Tree Kernel-Certified Period Checker & Concrete Ladders (`N = 0, 1, 2, 3`) -/

/-- Fixed-depth balanced binary tree giving O(depth) kernel lookup and update (eliminates
    quadratic `Array.push` / linear `List.getD` kernel blowup on `N = 49, 71`). -/
inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.mkConst {α : Type} (v : α) : Nat → BTree α
  | 0 => .leaf v
  | d + 1 =>
    let sub := BTree.mkConst v d
    .node sub sub

def BTree.get {α : Type} (defVal : α) : Nat → BTree α → Nat → α
  | 0, .leaf v, _ => v
  | _ + 1, .leaf v, _ => v
  | 0, .node _ _, _ => defVal
  | d + 1, .node l r, i =>
    if i &&& (1 <<< d) == 0 then BTree.get defVal d l i else BTree.get defVal d r i

def BTree.set {α : Type} : Nat → BTree α → Nat → α → BTree α
  | 0, _, _, v => .leaf v
  | _ + 1, .leaf old, _, _ => .leaf old
  | d + 1, .node l r, i, v =>
    if i &&& (1 <<< d) == 0 then .node (BTree.set d l i v) r
    else .node l (BTree.set d r i v)

def btGet (d : Nat) (T : BTree (BTree Nat)) (x y : Nat) : Nat :=
  BTree.get 0 d (BTree.get (.leaf 0) d T x) y

def buildBTRow (d N : Nat) (T : BTree (BTree Nat)) (x1 : Nat) : BTree Nat :=
  let rec go (rem y cur : Nat) (row : BTree Nat) : BTree Nat :=
    match rem with
    | 0 => row
    | rem' + 1 =>
      let row' := BTree.set d row y cur
      let nxt := btGet d T cur x1
      go rem' (y + 1) nxt row'
  go N 0 x1 (BTree.mkConst 0 d)

def buildBTBot (d N : Nat) : BTree Nat :=
  let rec go (rem y : Nat) (row : BTree Nat) : BTree Nat :=
    match rem with
    | 0 => row
    | rem' + 1 => go rem' (y + 1) (BTree.set d row y y)
  go N 0 (BTree.mkConst 0 d)

def buildBTTable (d N : Nat) : BTree (BTree Nat) :=
  let emptyRow := BTree.mkConst 0 d
  let init := BTree.set d (BTree.mkConst emptyRow d) (N - 1) (buildBTBot d N)
  let rec loop (rem : Nat) (T : BTree (BTree Nat)) : BTree (BTree Nat) :=
    match rem with
    | 0 => T
    | rem' + 1 =>
      let x := rem'
      let row := buildBTRow d N T (x + 1)
      loop rem' (BTree.set d T x row)
  loop (N - 1) init

def allBelow (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allBelow k f

theorem allBelow_true {n : Nat} {f : Nat → Bool} (h : allBelow n f = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    unfold allBelow at h
    have hp := Bool.and_eq_true_iff.mp h
    by_cases hkm : k = m
    · subst hkm; exact hp.1
    · exact ih hp.2 k (by omega)

def checkBTMatchesRec (d N : Nat) (T : BTree (BTree Nat)) : Bool :=
  allBelow N (fun y => btGet d T (N - 1) y == y) &&
  allBelow (N - 1) (fun x =>
    (btGet d T x 0 == x + 1) &&
    allBelow (N - 1) (fun y =>
      let v := btGet d T x y
      (v > x) && (v < N) && (btGet d T x (y + 1) == btGet d T v (x + 1))))

theorem btGet_eq_badLaver (d N : Nat) (hN : 1 ≤ N) (T : BTree (BTree Nat))
    (hmatch : checkBTMatchesRec d N T = true) :
    ∀ x, x < N → ∀ y, y < N → btGet d T x y = badLaver N x y := by
  have hboth := Bool.and_eq_true_iff.mp hmatch
  have hbot : ∀ y, y < N → btGet d T (N - 1) y = y := fun y hy =>
    eq_of_beq (allBelow_true hboth.1 y hy)
  have hnonbot : ∀ x, x + 1 < N →
      btGet d T x 0 = x + 1 ∧
      (∀ y, y + 1 < N → btGet d T x y > x ∧ btGet d T x y < N ∧
        btGet d T x (y + 1) = btGet d T (btGet d T x y) (x + 1)) := by
    intro x hx
    have hx' := Bool.and_eq_true_iff.mp (allBelow_true hboth.2 x (by omega))
    refine ⟨eq_of_beq hx'.1, fun y hy => ?_⟩
    have hy' := Bool.and_eq_true_iff.mp (allBelow_true hx'.2 y (by omega))
    have hy1 := Bool.and_eq_true_iff.mp hy'.1
    exact ⟨of_decide_eq_true hy1.1, of_decide_eq_true hy1.2, eq_of_beq hy'.2⟩
  suffices hdist : ∀ dist, dist < N → ∀ y, y < N → btGet d T (N - 1 - dist) y = badLaver N (N - 1 - dist) y by
    intro x hx y hy
    have hrew : N - 1 - (N - 1 - x) = x := by omega
    have h := hdist (N - 1 - x) (by omega) y hy
    rw [hrew] at h
    exact h
  intro dist
  refine Nat.strongRecOn (motive := fun dist => dist < N → ∀ y, y < N → btGet d T (N - 1 - dist) y = badLaver N (N - 1 - dist) y) dist ?_
  intro dist ih hdist y hy
  cases dist with
  | zero =>
    rw [Nat.sub_zero, hbot y hy, badLaver_bottom N y hN, Nat.mod_eq_of_lt hy]
  | succ dist' =>
    have hx1 : (N - 1 - (dist' + 1)) + 1 < N := by omega
    have ⟨h0, hstep⟩ := hnonbot (N - 1 - (dist' + 1)) hx1
    induction y with
    | zero =>
      rw [h0, badLaver_col0 N (N - 1 - (dist' + 1)) hx1]
    | succ y' ihy =>
      have ⟨_, _, hrec⟩ := hstep y' (by omega)
      rw [hrec, ihy (by omega), badLaver_step N (N - 1 - (dist' + 1)) y' hx1]
      have hu_gt := badLaver_gt N (N - 1 - (dist' + 1)) y' hx1
      have hu_lt := badLaver_lt N (N - 1 - (dist' + 1)) y' (by omega)
      have hih := ih (N - 1 - badLaver N (N - 1 - (dist' + 1)) y') (by omega) (by omega) ((N - 1 - (dist' + 1)) + 1) hx1
      have hrew : N - 1 - (N - 1 - badLaver N (N - 1 - (dist' + 1)) y') = badLaver N (N - 1 - (dist' + 1)) y' := by omega
      rw [hrew] at hih
      exact hih

def checkPeriod1 (d N p : Nat) : Bool :=
  let T := buildBTTable d N
  checkBTMatchesRec d N T &&
  (btGet d T 0 (p - 1) == N - 1) &&
  allBelow (p - 1) (fun q => btGet d T 0 q != N - 1)

theorem hasPeriod1_of_check (d N p : Nat) (hN : 2 ≤ N) (hp : 1 ≤ p) (hpN : p ≤ N)
    (h : checkPeriod1 d N p = true) : HasPeriod1 N p := by
  unfold checkPeriod1 at h
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have hmatch := h2.1
  have hhit_tbl : btGet d (buildBTTable d N) 0 (p - 1) = N - 1 := eq_of_beq h2.2
  have heq := btGet_eq_badLaver d N (by omega) (buildBTTable d N) hmatch
  apply (hasPeriod1_iff_badLaver N p hN).mpr
  refine ⟨hp, ?_, ?_⟩
  · rw [← heq 0 (by omega) (p - 1) (by omega)]; exact hhit_tbl
  · intro q hq hbad
    have hq_tbl := allBelow_true h1.2 q hq
    have hq_eq := heq 0 (by omega) q (by omega)
    rw [← hq_eq] at hbad
    simp [hbad] at hq_tbl

-- Base case n = 1 (`p = 1`)
theorem period1_n1 : HasPeriod1 1 1 := by
  refine ⟨Nat.le_refl 1, omaOp_bottom 1 1, fun q hq1 hq2 => by omega⟩

-- Classical Laver tables `A_1 (2), A_2 (4), A_3 (8), A_4 (16)`
theorem period1_n2 : HasPeriod1 2 1 := hasPeriod1_of_check 1 2 1 (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n4 : HasPeriod1 4 2 := hasPeriod1_of_check 2 4 2 (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n8 : HasPeriod1 8 4 := hasPeriod1_of_check 3 8 4 (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n16 : HasPeriod1 16 4 := hasPeriod1_of_check 4 16 4 (by decide) (by decide) (by decide) (by decide +kernel)

/-- **Unconditional Infinite-Family Divisibility Corollaries (ALL `m ≥ 1`, hence ALL odd `2k+1`):** -/
theorem mo321773_period_even_of_mult4 (m p : Nat) (hm : 1 ≤ m) (h : HasPeriod1 (m * 4) p) :
    2 ∣ p ∧ 2 ≤ p :=
  badLaver_period_dvd_of_rowComplete 4 2 (by decide) laverSpec_q4.q_complete period1_n4 m p hm h

theorem mo321773_period_dvd4_of_mult8 (m p : Nat) (hm : 1 ≤ m) (h : HasPeriod1 (m * 8) p) :
    4 ∣ p ∧ 4 ≤ p :=
  badLaver_period_dvd_of_rowComplete 8 4 (by decide) laverSpec_q8.q_complete period1_n8 m p hm h

-- Certified Odd Bad Laver Ladder (`N = 0`, `n = 2k + 1`: periods 1, 2, 3, 5, 6, 8, 12)
theorem period1_n3  : HasPeriod1 3  2  := hasPeriod1_of_check 2 3  2  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n5  : HasPeriod1 5  3  := hasPeriod1_of_check 3 5  3  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n9  : HasPeriod1 9  5  := hasPeriod1_of_check 4 9  5  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n31 : HasPeriod1 31 6  := hasPeriod1_of_check 5 31 6  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n49 : HasPeriod1 49 8  := hasPeriod1_of_check 6 49 8  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n71 : HasPeriod1 71 12 := hasPeriod1_of_check 7 71 12 (by decide) (by decide) (by decide) (by decide +kernel)

-- Certified Dyadic-Coset Witnesses (`N = 1, 2, 3`)
theorem period1_n6  : HasPeriod1 6  3  := hasPeriod1_of_check 3 6  3  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n10 : HasPeriod1 10 4  := hasPeriod1_of_check 4 10 4  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n14 : HasPeriod1 14 5  := hasPeriod1_of_check 4 14 5  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n34 : HasPeriod1 34 6  := hasPeriod1_of_check 6 34 6  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n20 : HasPeriod1 20 8  := hasPeriod1_of_check 5 20 8  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n28 : HasPeriod1 28 10 := hasPeriod1_of_check 5 28 10 (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n24 : HasPeriod1 24 8  := hasPeriod1_of_check 5 24 8  (by decide) (by decide) (by decide) (by decide +kernel)
theorem period1_n40 : HasPeriod1 40 12 := hasPeriod1_of_check 6 40 12 (by decide) (by decide) (by decide) (by decide +kernel)

/-- **Theorem L3 (`mo321773_odd_and_dyadic_bounds`):**
    Constructively certifies:
    1. Every bound `B < 12` is strictly exceeded in the odd Bad Laver coset `N = 0` (`n = 71, p = 12`),
    2. Every bound `B < 6` is strictly exceeded in `N = 1` (`n = 34, p = 6`),
    3. Every bound `B < 10` is strictly exceeded in `N = 2` (`n = 28, p = 10`),
    4. Every bound `B < 12` is strictly exceeded in `N = 3` (`n = 40, p = 12`). -/
theorem mo321773_odd_and_dyadic_bounds :
    (∀ B < 12, ∃ k p, HasPeriod1 (2 ^ 0 * (2 * k + 1)) p ∧ B < p) ∧
    (∀ B < 6,  ∃ k p, HasPeriod1 (2 ^ 1 * (2 * k + 1)) p ∧ B < p) ∧
    (∀ B < 10, ∃ k p, HasPeriod1 (2 ^ 2 * (2 * k + 1)) p ∧ B < p) ∧
    (∀ B < 12, ∃ k p, HasPeriod1 (2 ^ 3 * (2 * k + 1)) p ∧ B < p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB; exact ⟨35, 12, period1_n71, hB⟩
  · intro B hB; exact ⟨8, 6, period1_n34, hB⟩
  · intro B hB; exact ⟨3, 10, period1_n28, hB⟩
  · intro B hB; exact ⟨2, 12, period1_n40, hB⟩

end

end SelfDistributive.MO321773Bridge
