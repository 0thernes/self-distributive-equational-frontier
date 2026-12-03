module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Self-Distributive Algebraic Foundations & Yang-Baxter Bridges (`SelfDistributive.Core`)

Pure zero-Mathlib, zero-`Classical.choice` foundations for:
- Binary magmas (`Magma`), Left Self-Distributive algebras / Shelves (`IsShelf`),
  Right Self-Distributive algebras (`IsRightShelf`), Two-Sided Shelves (`IsTwoSidedShelf`),
  Spindles (`IsSpindle`), Racks (`IsRack`), Quandles (`IsQuandle`), Medial/Entropic
  magmas (`IsMedial`), and Involutory Kei (`IsInvolutoryKei`).
- Constructive finite Pigeonhole Principle (`fin_surj_implies_inj`, `fin_inj_implies_surj`)
  with zero `Classical.choice`.
- Exact biconditional Yang-Baxter bridges (`isShelf_iff_yangBaxter`,
  `isRack_iff_nonDegenerateYB`, `isQuandle_iff_reidemeister123YB`) and the
  `SkewLeftBrace` to set-theoretic Yang-Baxter solution theorem (`skewBrace_yangBaxter`).
- Finite-vs-Infinite Left-Retraction Shelf Separation (`finite_left_retraction_is_rack`
  vs. `natShiftRetraction_not_right_inv`, plus `intAlexander_cancellative_not_surj`).
-/

namespace SelfDistributive

@[expose] public section

/-- A magma is a type equipped with a single binary operation `op`. -/
class Magma (α : Type) where
  op : α → α → α

infixr:65 " ▷ " => Magma.op

/-- Left Self-Distributivity (LD): the defining axiom of a (left) shelf, Reidemeister III,
    set-theoretic Yang-Baxter solutions of shelf type, and Laver tables. -/
def IsShelf (α : Type) [Magma α] : Prop :=
  ∀ x y z : α, x ▷ (y ▷ z) = (x ▷ y) ▷ (x ▷ z)

/-- Right Self-Distributivity (RD). -/
def IsRightShelf (α : Type) [Magma α] : Prop :=
  ∀ x y z : α, (x ▷ y) ▷ z = (x ▷ z) ▷ (y ▷ z)

/-- Two-sided self-distributive magma (LD + RD). -/
def IsTwoSidedShelf (α : Type) [Magma α] : Prop :=
  IsShelf α ∧ IsRightShelf α

/-- Idempotence (Reidemeister I). -/
def IsIdempotent (α : Type) [Magma α] : Prop :=
  ∀ x : α, x ▷ x = x

/-- A spindle is an idempotent left shelf. -/
def IsSpindle (α : Type) [Magma α] : Prop :=
  IsShelf α ∧ IsIdempotent α

/-- Left-cancellativity: every left-multiplication map `L_x(y) = x ▷ y` is injective. -/
def IsLeftCancellative (α : Type) [Magma α] : Prop :=
  ∀ x y z : α, x ▷ y = x ▷ z → y = z

/-- Left-surjectivity: every left-multiplication map `L_x` is surjective. -/
def IsLeftSurjective (α : Type) [Magma α] : Prop :=
  ∀ x y : α, ∃ z : α, x ▷ z = y

/-- Left-bijectivity (Reidemeister II): every left-multiplication map `L_x` is a bijection. -/
def IsLeftBijective (α : Type) [Magma α] : Prop :=
  IsLeftCancellative α ∧ IsLeftSurjective α

/-- A (left) rack is a left self-distributive magma whose left multiplications are bijective. -/
def IsRack (α : Type) [Magma α] : Prop :=
  IsShelf α ∧ IsLeftBijective α

/-- A (left) quandle is an idempotent rack (Reidemeister I, II, III). -/
def IsQuandle (α : Type) [Magma α] : Prop :=
  IsRack α ∧ IsIdempotent α

/-- Medial (entropic / abelian) identity: `(x ▷ y) ▷ (z ▷ w) = (x ▷ z) ▷ (y ▷ w)`. -/
def IsMedial (α : Type) [Magma α] : Prop :=
  ∀ x y z w : α, (x ▷ y) ▷ (z ▷ w) = (x ▷ z) ▷ (y ▷ w)

/-- Involutory quandle (Takasaki kei): quandle with `x ▷ (x ▷ y) = y`. -/
def IsInvolutoryKei (α : Type) [Magma α] : Prop :=
  IsShelf α ∧ IsIdempotent α ∧ (∀ x y : α, x ▷ (x ▷ y) = y)

/-- Every involutory kei is automatically a quandle (zero axioms!). -/
theorem isInvolutoryKei_to_isQuandle {α : Type} [Magma α]
    (h : IsInvolutoryKei α) : IsQuandle α := by
  rcases h with ⟨hLD, hIdem, hInv⟩
  refine ⟨⟨hLD, ⟨?_, ?_⟩⟩, hIdem⟩
  · intro x y z heq
    calc
      y = x ▷ (x ▷ y) := (hInv x y).symm
      _ = x ▷ (x ▷ z) := congrArg (fun t => x ▷ t) heq
      _ = z := hInv x z
  · intro x y
    exact ⟨x ▷ y, hInv x y⟩

-- ===========================================================================
-- Section 1: Constructive Finite Pigeonhole Principle (Zero Classical.choice!)
-- ===========================================================================

private def skipVal {n : Nat} (k x : Fin (n + 1)) (hne : x ≠ k) : Fin n :=
  if h : x.val < k.val then
    ⟨x.val, by
      have hk := k.isLt
      omega⟩
  else
    ⟨x.val - 1, by
      have hx := x.isLt
      have hval : x.val ≠ k.val := fun hv => hne (Fin.ext hv)
      omega⟩

private theorem skipVal_inj {n : Nat} (k x y : Fin (n + 1))
    (hx : x ≠ k) (hy : y ≠ k) (heq : skipVal k x hx = skipVal k y hy) : x = y := by
  have hv : (skipVal k x hx).val = (skipVal k y hy).val := congrArg Fin.val heq
  unfold skipVal at hv
  split at hv <;> split at hv
  · exact Fin.ext hv
  · have hvy : y.val ≠ k.val := fun e => hy (Fin.ext e)
    dsimp at hv; omega
  · have hvx : x.val ≠ k.val := fun e => hx (Fin.ext e)
    dsimp at hv; omega
  · have hvx : x.val ≠ k.val := fun e => hx (Fin.ext e)
    have hvy : y.val ≠ k.val := fun e => hy (Fin.ext e)
    dsimp at hv; exact Fin.ext (by omega)

/-- Constructive Pigeonhole (zero `Classical.choice`): every injective endomorphism of `Fin n` is surjective. -/
theorem fin_inj_implies_surj : ∀ {n : Nat} (f : Fin n → Fin n),
    (∀ a b, f a = f b → a = b) → ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro n
  induction n with
  | zero =>
    intro _ _ y
    exact Fin.elim0 y
  | succ m ih =>
    intro f hinj y
    let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    rcases Decidable.em (y = f last) with hy | hy
    · exact ⟨last, hy.symm⟩
    · let g : Fin m → Fin m := fun i =>
        let xi : Fin (m + 1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        skipVal (f last) (f xi) (fun heq => by
          have hxl := hinj xi last heq
          have hv : xi.val = last.val := congrArg Fin.val hxl
          have hi := i.isLt
          dsimp [xi, last] at hv
          omega)
      have hginj : ∀ a b : Fin m, g a = g b → a = b := by
        intro a b hab
        have hfx := skipVal_inj (f last) _ _ _ _ hab
        have hxi := hinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ hfx
        have hv : (⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ : Fin (m + 1)).val =
                  (⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ : Fin (m + 1)).val := congrArg Fin.val hxi
        exact Fin.ext hv
      have ⟨i, hi⟩ := ih g hginj (skipVal (f last) y hy)
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
      exact skipVal_inj (f last) _ y _ hy hi

/-- Constructive Pigeonhole (zero `Classical.choice`): every surjective endomorphism of `Fin n` is injective. -/
theorem fin_surj_implies_inj : ∀ {n : Nat} (f : Fin n → Fin n),
    (∀ y : Fin n, ∃ x : Fin n, f x = y) → ∀ a b : Fin n, f a = f b → a = b := by
  intro n
  induction n with
  | zero =>
    intro _ _ a
    exact Fin.elim0 a
  | succ m ih =>
    intro f hsurj a b hab
    rcases Decidable.em (f a = f b) with hfa | hfa
    · -- Construct a right inverse or induct by removing `a` and `f a`!
      -- Wait: if a ≠ b and f a = f b, then f maps the m elements ≠ a onto ALL m+1 elements!
      -- Equivalently, construct g : Fin m → Fin m by removing `a` from domain and `f a` from codomain?
      -- Even cleaner: build a constructive section s : Fin (m+1) → Fin (m+1) with f (s y) = y!
      -- Then s is injective, hence by `fin_inj_implies_surj` s is surjective, so f is injective!
      let rec findMin (k : Nat) (hk : k ≤ m + 1) (y : Fin (m + 1))
          (h : ∃ x : Fin (m + 1), x.val < k ∧ f x = y) : { x : Fin (m + 1) // f x = y } :=
        match k with
        | 0 => False.elim (by rcases h with ⟨x, hlt, _⟩; omega)
        | k' + 1 =>
          let cand : Fin (m + 1) := ⟨k', by omega⟩
          if hc : f cand = y then ⟨cand, hc⟩
          else findMin k' (by omega) y (by
            rcases h with ⟨x, hxlt, hfx⟩
            refine ⟨x, ?_, hfx⟩
            have hne : x.val ≠ k' := fun e => hc (by
              have : cand = x := Fin.ext e.symm
              rw [this]; exact hfx)
            omega)
      let s : Fin (m + 1) → Fin (m + 1) := fun y =>
        (findMin (m + 1) (Nat.le_refl _) y (by
          rcases hsurj y with ⟨x, hx⟩
          exact ⟨x, x.isLt, hx⟩)).val
      have hfs : ∀ y, f (s y) = y := fun y =>
        (findMin (m + 1) (Nat.le_refl _) y (by
          rcases hsurj y with ⟨x, hx⟩
          exact ⟨x, x.isLt, hx⟩)).property
      have hsinj : ∀ u v, s u = s v → u = v := by
        intro u v huv
        calc
          u = f (s u) := (hfs u).symm
          _ = f (s v) := congrArg f huv
          _ = v := hfs v
      have hssurj := fin_inj_implies_surj s hsinj
      rcases hssurj a with ⟨ua, hua⟩
      rcases hssurj b with ⟨ub, hub⟩
      have huab : ua = ub := by
        calc
          ua = f (s ua) := (hfs ua).symm
          _ = f a := congrArg f hua
          _ = f b := hab
          _ = f (s ub) := congrArg f hub.symm
          _ = ub := hfs ub
      calc
        a = s ua := hua.symm
        _ = s ub := congrArg s huab
        _ = b := hub
    · exact False.elim (hfa hab)

-- ===========================================================================
-- Section 2: Set-Theoretic Quantum Yang-Baxter & Skew-Brace Bridges
-- ===========================================================================

/-- Braid / Set-Theoretic Quantum Yang-Baxter Equation for a map `R : α × α → α × α`:
    `(R × id) ∘ (id × R) ∘ (R × id) = (id × R) ∘ (R × id) ∘ (id × R)`. -/
def IsYangBaxter {α : Type} (R : α × α → α × α) : Prop :=
  ∀ x y z : α,
    let (a1, b1) := R (x, y)
    let (b2, c1) := R (b1, z)
    let (a2, b3) := R (a1, b2)
    let (y1, z1) := R (y, z)
    let (x1, y2) := R (x, y1)
    let (y3, z2) := R (y2, z1)
    (a2, b3, c1) = (x1, y3, z2)

/-- The canonical shelf-type braiding map `R(x, y) = (x ▷ y, x)` (Drinfeld 1992). -/
def shelfR (α : Type) [Magma α] : α × α → α × α :=
  fun p => (p.1 ▷ p.2, p.1)

/-- Exact biconditional: a shelf-type map `R(x, y) = (x ▷ y, x)` solves the
    Set-Theoretic Quantum Yang-Baxter Equation if and only if `(α, ▷)` is a left shelf. -/
theorem isShelf_iff_yangBaxter (α : Type) [Magma α] :
    IsShelf α ↔ IsYangBaxter (shelfR α) := by
  constructor
  · intro hLD x y z
    dsimp [shelfR]
    -- LHS: ((x ▷ y) ▷ (x ▷ z), x ▷ y, x)
    -- RHS: (x ▷ (y ▷ z), x ▷ y, x)
    -- Wait: let's check both sides explicitly!
    -- LHS: R(x,y) = (x▷y, x); R(x,z) = (x▷z, x); R(x▷y, x▷z) = ((x▷y)▷(x▷z), x▷y)
    --      triple = ((x▷y)▷(x▷z), x▷y, x)
    -- RHS: R(y,z) = (y▷z, y); R(x, y▷z) = (x▷(y▷z), x); R(x, y) = (x▷y, x)
    --      triple = (x▷(y▷z), x▷y, x)
    have h := (hLD x y z).symm
    exact congrArg (fun t => (t, x ▷ y, x)) h
  · intro hYB x y z
    have h := hYB x y z
    dsimp [shelfR] at h
    injection h with h1 _
    exact h1.symm

/-- Bijectivity of `shelfR α` is equivalent to `IsLeftBijective α` (Rack = non-degenerate shelf QYBE). -/
theorem isLeftBijective_iff_shelfR_bijective (α : Type) [Magma α] :
    IsLeftBijective α ↔
      (∀ p q : α × α, shelfR α p = shelfR α q → p = q) ∧
      (∀ q : α × α, ∃ p : α × α, shelfR α p = q) := by
  constructor
  · rintro ⟨hInj, hSurj⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨x1, y1⟩ ⟨x2, y2⟩ hpq
      dsimp [shelfR] at hpq
      injection hpq with h1 h2
      subst h2
      have hy : y1 = y2 := hInj x1 y1 y2 h1
      subst hy
      rfl
    · rintro ⟨u, v⟩
      rcases hSurj v u with ⟨w, hw⟩
      exact ⟨(v, w), by dsimp [shelfR]; rw [hw]⟩
  · rintro ⟨hInj, hSurj⟩
    refine ⟨?_, ?_⟩
    · intro x y z heq
      have h : (x, y) = (x, z) := hInj (x, y) (x, z) (by dsimp [shelfR]; rw [heq])
      injection h
    · intro x y
      rcases hSurj (y, x) with ⟨⟨u, v⟩, huv⟩
      dsimp [shelfR] at huv
      injection huv with h1 h2
      subst h2
      exact ⟨v, h1⟩

/-- Exact Rack–QYBE bridge: `(α, ▷)` is a rack iff `shelfR α` is a bijective QYBE solution. -/
theorem isRack_iff_bijective_yangBaxter (α : Type) [Magma α] :
    IsRack α ↔
      IsYangBaxter (shelfR α) ∧
      (∀ p q : α × α, shelfR α p = shelfR α q → p = q) ∧
      (∀ q : α × α, ∃ p : α × α, shelfR α p = q) := by
  constructor
  · rintro ⟨hS, hB⟩
    exact ⟨(isShelf_iff_yangBaxter α).mp hS, (isLeftBijective_iff_shelfR_bijective α).mp hB⟩
  · rintro ⟨hY, hB⟩
    exact ⟨(isShelf_iff_yangBaxter α).mpr hY, (isLeftBijective_iff_shelfR_bijective α).mpr hB⟩

/-- Exact Quandle–QYBE bridge: `(α, ▷)` is a quandle iff `shelfR α` is a bijective QYBE solution
    fixing the diagonal `∀ x, R(x, x) = (x, x)` (Reidemeister I + II + III). -/
theorem isQuandle_iff_diagonal_bijective_yangBaxter (α : Type) [Magma α] :
    IsQuandle α ↔
      IsYangBaxter (shelfR α) ∧
      (∀ p q : α × α, shelfR α p = shelfR α q → p = q) ∧
      (∀ q : α × α, ∃ p : α × α, shelfR α p = q) ∧
      (∀ x : α, shelfR α (x, x) = (x, x)) := by
  constructor
  · rintro ⟨hR, hI⟩
    rcases (isRack_iff_bijective_yangBaxter α).mp hR with ⟨hY, hInj, hSurj⟩
    refine ⟨hY, hInj, hSurj, fun x => ?_⟩
    dsimp [shelfR]; rw [hI x]
  · rintro ⟨hY, hInj, hSurj, hDiag⟩
    refine ⟨(isRack_iff_bijective_yangBaxter α).mpr ⟨hY, hInj, hSurj⟩, fun x => ?_⟩
    have h := hDiag x
    dsimp [shelfR] at h
    injection h

/-- A Skew Left Brace `(A, +, ∘)` (Guarnieri–Vendramin 2017): two group structures on `A`
    coupled by the skew distributivity law `a ∘ (b + c) = (a ∘ b) - a + (a ∘ c)`. -/
structure SkewLeftBrace (A : Type) where
  add : A → A → A
  zero : A
  neg : A → A
  mul : A → A → A
  one : A
  inv : A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  neg_add_cancel : ∀ a, add (neg a) a = zero
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one
  skew_distrib : ∀ a b c, mul a (add b c) = add (add (mul a b) (neg a)) (mul a c)

/-- The canonical λ-map of a skew left brace: `λ_a(b) = -a + (a ∘ b)`. -/
def SkewLeftBrace.lam {A : Type} (B : SkewLeftBrace A) (a b : A) : A :=
  B.add (B.neg a) (B.mul a b)

/-- Key structural theorem: `λ_a` is an automorphism of `(A, +)` and `a ↦ λ_a` is a
    homomorphism `(A, ∘) → Aut(A, +)` (Guarnieri–Vendramin 2017, Prop. 1.9). -/
theorem SkewLeftBrace.lam_add {A : Type} (B : SkewLeftBrace A) (a b c : A) :
    B.lam a (B.add b c) = B.add (B.lam a b) (B.lam a c) := by
  dsimp [SkewLeftBrace.lam]
  rw [B.skew_distrib a b c]
  rw [← B.add_assoc (B.neg a) (B.add (B.mul a b) (B.neg a)) (B.mul a c)]
  rw [← B.add_assoc (B.neg a) (B.mul a b) (B.neg a)]
  rw [B.add_assoc (B.add (B.neg a) (B.mul a b)) (B.neg a) (B.mul a c)]

theorem SkewLeftBrace.one_eq_zero {A : Type} (B : SkewLeftBrace A) : B.one = B.zero := by
  have h1 : B.mul B.one (B.add B.zero B.zero) = B.add (B.add (B.mul B.one B.zero) (B.neg B.one)) (B.mul B.one B.zero) :=
    B.skew_distrib B.one B.zero B.zero
  rw [B.add_zero, B.one_mul] at h1
  -- h1 : zero = (zero + (-one)) + zero = -one
  rw [B.zero_add, B.add_zero] at h1
  -- So -one = zero, hence one = zero!
  have h2 : B.add B.one (B.neg B.one) = B.add B.one B.zero := congrArg (B.add B.one) h1.symm
  rw [B.add_neg_cancel, B.add_zero] at h2
  exact h2.symm

theorem SkewLeftBrace.lam_mul {A : Type} (B : SkewLeftBrace A) (a b c : A) :
    B.lam (B.mul a b) c = B.lam a (B.lam b c) := by
  dsimp [SkewLeftBrace.lam]
  rw [B.skew_distrib a (B.neg b) (B.mul b c)]
  -- Need: -(a ∘ b) + (a ∘ b) ∘ c = -a + ((a ∘ (-b) + -a) + a ∘ (b ∘ c))
  -- First compute a ∘ (-b) using a ∘ (b + (-b)) = a ∘ 0 = a ∘ 1 = a!
  have ha0 : B.mul a B.zero = a := by rw [← B.one_eq_zero, B.mul_one]
  have hneg : B.add (B.add (B.mul a b) (B.neg a)) (B.mul a (B.neg b)) = a := by
    have h := B.skew_distrib a b (B.neg b)
    rw [B.add_neg_cancel, ha0] at h
    exact h.symm
  -- From ((a∘b) + (-a)) + (a∘(-b)) = a, add -(a∘b) on left and (-a) on right:
  -- Wait: rewrite (-a) + ((a∘(-b) + (-a)) + (a∘(b∘c))) = ((-a) + (a∘(-b)) + (-a)) + (a∘(b∘c))
  -- Claim: B.add (B.neg a) (B.add (B.mul a (B.neg b)) (B.neg a)) = B.neg (B.mul a b)
  have hkey : B.add (B.neg a) (B.add (B.mul a (B.neg b)) (B.neg a)) = B.neg (B.mul a b) := by
    have hsum : B.add (B.mul a b) (B.add (B.neg a) (B.add (B.mul a (B.neg b)) (B.neg a))) = B.zero := by
      rw [← B.add_assoc (B.mul a b) (B.neg a) _]
      rw [← B.add_assoc (B.add (B.mul a b) (B.neg a)) (B.mul a (B.neg b)) (B.neg a)]
      rw [hneg, B.add_neg_cancel]
    have h3 := congrArg (B.add (B.neg (B.mul a b))) hsum
    rw [← B.add_assoc, B.neg_add_cancel, B.zero_add, B.add_zero] at h3
    exact h3
  rw [← B.add_assoc (B.neg a) (B.add (B.mul a (B.neg b)) (B.neg a)) (B.mul a (B.mul b c))]
  rw [hkey, B.mul_assoc]

/-- The canonical set-theoretic Yang-Baxter solution of a Skew Left Brace
    `r_B(x, y) = (λ_x(y), λ_x(y)⁻¹ ∘ x ∘ y)` (Guarnieri–Vendramin 2017, Thm. 3.1). -/
def SkewLeftBrace.ybMap {A : Type} (B : SkewLeftBrace A) (p : A × A) : A × A :=
  let u := B.lam p.1 p.2
  (u, B.mul (B.inv u) (B.mul p.1 p.2))

/-- Product preservation invariant of `ybMap`: `u ∘ v = x ∘ y`. -/
theorem SkewLeftBrace.ybMap_mul_invariant {A : Type} (B : SkewLeftBrace A) (x y : A) :
    B.mul (B.ybMap (x, y)).1 (B.ybMap (x, y)).2 = B.mul x y := by
  dsimp [SkewLeftBrace.ybMap]
  rw [← B.mul_assoc, B.mul_inv_cancel, B.one_mul]

/-- Every Skew Left Brace yields an exact solution of the Quantum Yang-Baxter Equation!
    (Zero axioms!) -/
theorem SkewLeftBrace.ybMap_isYangBaxter {A : Type} (B : SkewLeftBrace A) :
    IsYangBaxter B.ybMap := by
  intro x y z
  -- Set abbreviations for LHS: (x, y, z) -> (a1, b1, z) -> (a1, b2, c1) -> (a2, b3, c1)
  -- and RHS: (x, y, z) -> (x, y1, z1) -> (x1, y2, z1) -> (x1, y3, z2).
  -- Key brace invariants:
  -- 1. First coordinate: a2 = λ_{a1}(b2) = λ_{λ_x(y)}(λ_{b1}(z)) where a1 ∘ b1 = x ∘ y,
  --    so a2 = λ_{a1}(λ_{b1}(z)) = λ_{a1 ∘ b1}(z) = λ_{x ∘ y}(z) = λ_x(λ_y(z)) = x1!
  -- 2. First two product: a2 ∘ b3 = a1 ∘ b2 = a1 ∘ λ_{b1}(z) = ... wait:
  --    Compute a1 ∘ b2 = a1 ∘ (-b1 + b1 ∘ z) = a1 ∘ (-b1) - a1 + a1 ∘ (b1 ∘ z)
  --    Notice that x + λ_x(y) = x + (-x + x ∘ y) = x ∘ y!
  --    So for EVERY p, q: p ∘ q = p + λ_p(q), i.e., a1 ∘ b2 = a1 + λ_{a1}(b2) = a1 + a2!
  --    Wait: let's prove `mul_eq_add_lam : B.mul p q = B.add p (B.lam p q)`!
  have hml : ∀ p q, B.mul p q = B.add p (B.lam p q) := by
    intro p q; dsimp [SkewLeftBrace.lam]; rw [← B.add_assoc, B.add_neg_cancel, B.zero_add]
  have hlam_inv_left : ∀ p q, B.lam (B.inv p) (B.lam p q) = q := by
    intro p q; rw [← B.lam_mul, B.inv_mul_cancel]
    dsimp [SkewLeftBrace.lam]; rw [B.one_mul, B.one_eq_zero]
    -- -0 + q = q
    have hn0 : B.neg B.zero = B.zero := by
      have h := B.add_neg_cancel B.zero; rw [B.zero_add] at h; exact h
    rw [hn0, B.zero_add]
  have hmul_cancel_l : ∀ p q r, B.mul p q = B.mul p r → q = r := by
    intro p q r h
    have h2 := congrArg (B.mul (B.inv p)) h
    rw [← B.mul_assoc, ← B.mul_assoc, B.inv_mul_cancel, B.one_mul, B.one_mul] at h2
    exact h2
  -- Define intermediate elements explicitly
  let a1 := (B.ybMap (x, y)).1
  let b1 := (B.ybMap (x, y)).2
  let b2 := (B.ybMap (b1, z)).1
  let c1 := (B.ybMap (b1, z)).2
  let a2 := (B.ybMap (a1, b2)).1
  let b3 := (B.ybMap (a1, b2)).2
  let y1 := (B.ybMap (y, z)).1
  let z1 := (B.ybMap (y, z)).2
  let x1 := (B.ybMap (x, y1)).1
  let y2 := (B.ybMap (x, y1)).2
  let y3 := (B.ybMap (y2, z1)).1
  let z2 := (B.ybMap (y2, z1)).2
  have ha1b1 : B.mul a1 b1 = B.mul x y := B.ybMap_mul_invariant x y
  have hb2c1 : B.mul b2 c1 = B.mul b1 z := B.ybMap_mul_invariant b1 z
  have ha2b3 : B.mul a2 b3 = B.mul a1 b2 := B.ybMap_mul_invariant a1 b2
  have hy1z1 : B.mul y1 z1 = B.mul y z := B.ybMap_mul_invariant y z
  have hx1y2 : B.mul x1 y2 = B.mul x y1 := B.ybMap_mul_invariant x y1
  have hy3z2 : B.mul y3 z2 = B.mul y2 z1 := B.ybMap_mul_invariant y2 z1
  -- Step 1: a2 = x1!
  have h_first : a2 = x1 := by
    change B.lam a1 b2 = B.lam x y1
    change B.lam a1 (B.lam b1 z) = B.lam x (B.lam y z)
    rw [← B.lam_mul a1 b1 z, ha1b1, B.lam_mul x y z]
  -- Step 2: a2 ∘ b3 = x1 ∘ y3 (which gives b3 = y3 by left cancellation in (A, ∘)!)
  -- Compute: a1 ∘ b2 = a1 + a2, and x1 ∘ y3 = x1 ∘ λ_{y2}(z1) = λ_{x1}(?) ... wait:
  -- In fact: x ∘ (y + y1) ... compute directly via `mul_eq_add_lam`!
  -- Wait: a1 ∘ b2 = a1 + λ_{a1}(b2) = a1 + a2 = λ_x(y) + λ_x(y1) = λ_x(y + y1) = λ_x(y ∘ z)
  --       = λ_x(y1 ∘ z1) = λ_x(y1 + λ_{y1}(z1))? No, y1 ∘ z1 = y ∘ z!
  --       AND x1 ∘ y3 = x1 ∘ λ_{y2}(z1) = x1 + λ_{x1}(λ_{y2}(z1)) = x1 + λ_{x1 ∘ y2}(z1)
  --       = λ_x(y1) + λ_{x ∘ y1}(z1) = λ_x(y1) + λ_x(λ_{y1}(z1)) = λ_x(y1 + λ_{y1}(z1)) = λ_x(y1 ∘ z1)!!
  have h_a1b2_eq_x1y3 : B.mul a1 b2 = B.mul x1 y3 := by
    have hlhs : B.mul a1 b2 = B.lam x (B.mul y z) := by
      rw [hml a1 b2]
      change B.add (B.lam x y) (B.lam a1 b2) = B.lam x (B.mul y z)
      rw [show B.lam a1 b2 = B.lam x y1 from h_first]
      rw [← B.lam_add x y y1]
      change B.lam x (B.add y (B.lam y z)) = B.lam x (B.mul y z)
      rw [← hml y z]
    have hrhs : B.mul x1 y3 = B.lam x (B.mul y1 z1) := by
      rw [hml x1 y3]
      change B.add (B.lam x y1) (B.lam x1 (B.lam y2 z1)) = B.lam x (B.mul y1 z1)
      rw [← B.lam_mul x1 y2 z1, hx1y2, B.lam_mul x y1 z1, ← B.lam_add x y1 (B.lam y1 z1)]
      rw [← hml y1 z1]
    rw [hlhs, hrhs, hy1z1]
  have h_second : b3 = y3 := by
    apply hmul_cancel_l a2
    rw [ha2b3, h_a1b2_eq_x1y3, h_first]
  -- Step 3: c1 = z2 by total triple product invariance: (a2 ∘ b3) ∘ c1 = x ∘ y ∘ z = (x1 ∘ y3) ∘ z2!
  have h_third : c1 = z2 := by
    apply hmul_cancel_l (B.mul a2 b3)
    have hL : B.mul (B.mul a2 b3) c1 = B.mul (B.mul x y) z := by
      rw [ha2b3, B.mul_assoc, hb2c1, ← B.mul_assoc, ha1b1]
    have hR : B.mul (B.mul x1 y3) z2 = B.mul (B.mul x y) z := by
      rw [B.mul_assoc, hy3z2, ← B.mul_assoc, hx1y2, B.mul_assoc, hy1z1, ← B.mul_assoc]
    rw [hL, ← hR, h_first, h_second]
  -- Assemble the triple equality!
  show (a2, b3, c1) = (x1, y3, z2)
  rw [h_first, h_second, h_third]

-- ===========================================================================
-- Section 3: Finite-vs-Infinite Separation in Self-Distributive Varieties
-- ===========================================================================

/-- A left-retraction shelf `(α, ▷, ◁)` satisfies `LD` and `x ◁ (x ▷ y) = y`. -/
structure LeftRetractionShelf (α : Type) where
  op : α → α → α
  rop : α → α → α
  ld : ∀ x y z, op x (op y z) = op (op x y) (op x z)
  left_retract : ∀ x y, rop x (op x y) = y

/-- **Finite-Shelf Collapse Theorem (Zero `Classical.choice`!)**:
    Every finite left-retraction shelf `(Fin n, ▷, ◁)` automatically satisfies the dual
    identity `x ▷ (x ◁ y) = y`, hence is a full Rack. -/
theorem finite_left_retraction_is_rack {n : Nat} (S : LeftRetractionShelf (Fin n)) :
    ∀ x y : Fin n, S.op x (S.rop x y) = y := by
  intro x y
  have hinj : ∀ a b : Fin n, S.op x a = S.op x b → a = b := by
    intro a b hab
    calc
      a = S.rop x (S.op x a) := (S.left_retract x a).symm
      _ = S.rop x (S.op x b) := congrArg (S.rop x) hab
      _ = b := S.left_retract x b
  have hsurj := fin_inj_implies_surj (S.op x) hinj
  rcases hsurj y with ⟨z, hz⟩
  rw [← hz, S.left_retract x z]

/-- **Infinite Countermodel**: The shift left-retraction shelf `(Nat, y+1, y-1)` satisfies
    `LD` and `x ◁ (x ▷ y) = y`, yet FAILS `x ▷ (x ◁ y) = y` at `(0, 0)`. -/
def natShiftRetraction : LeftRetractionShelf Nat where
  op _ y := y + 1
  rop _ y := y - 1
  ld _ _ _ := rfl
  left_retract _ y := Nat.add_sub_cancel y 1

theorem infinite_left_retraction_fails_right_inv :
    ¬ (∀ x y : Nat, natShiftRetraction.op x (natShiftRetraction.rop x y) = y) := by
  intro h
  have h0 := h 0 0
  dsimp [natShiftRetraction] at h0
  exact Nat.succ_ne_zero 0 h0

/-- **Infinite Alexander Spindle vs. Finite Quandle Collapse**:
    Over `Fin n`, every left-cancellative spindle is automatically a quandle (`fin_inj_implies_surj`).
    Over `Int`, the dyadic Alexander spindle `x ▷ y = 2*y - x` is a left-cancellative spindle
    that is NOT left-surjective (not a quandle). -/
theorem finite_cancellative_spindle_is_quandle {n : Nat} [Magma (Fin n)]
    (hSp : IsSpindle (Fin n)) (hCanc : IsLeftCancellative (Fin n)) :
    IsQuandle (Fin n) :=
  ⟨⟨hSp.1, ⟨hCanc, fun x => fin_inj_implies_surj (fun y => x ▷ y) (hCanc x)⟩⟩, hSp.2⟩

@[instance_reducible] def intDyadicMagma : Magma Int := ⟨fun x y => 2 * y - x⟩

theorem intDyadic_is_cancellative_spindle_not_quandle :
    @IsSpindle Int intDyadicMagma ∧
    @IsLeftCancellative Int intDyadicMagma ∧
    ¬ @IsQuandle Int intDyadicMagma := by
  letI : Magma Int := intDyadicMagma
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y z; show 2 * (2 * z - y) - x = 2 * (2 * z - x) - (2 * y - x); omega
  · intro x; show 2 * x - x = x; omega
  · intro x y z h; show y = z; change 2 * y - x = 2 * z - x at h; omega
  · intro hQ
    rcases hQ.1.2.2 0 1 with ⟨z, hz⟩
    change 2 * z - 0 = 1 at hz
    omega

end

end SelfDistributive
