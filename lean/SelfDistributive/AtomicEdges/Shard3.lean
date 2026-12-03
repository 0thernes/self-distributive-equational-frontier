module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.HardEdges
public import SelfDistributive.FiniteZeropotent

/-! # Atomic Chiral LD Implication Proofs — Shard 3 (213 theorems) -/

namespace SelfDistributive.AtomicEdges

open SelfDistributive SelfDistributive.Equations

@[expose] public section

theorem atomic_256_51 : Implies Eq256 Eq51 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hLD (x) (x) (y)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s24 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrL (x) (((s2 (x)).symm).symm)) ((s3 (x) (x)).symm)).symm)
  have s26 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s24 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  have s27 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => (Eq.trans (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (congrR (((x ▷ x) ▷ y)) (((s24 (x)).symm).symm)) ((hLD ((x ▷ x)) (y) (x)).symm))) (congrL ((y ▷ x)) ((s26 (x)).symm)))
  have s28 : ∀ x y : α, x = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrL (y) (((s26 (x)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  have s36 : ∀ x y z : α, x = (x ▷ (y ▷ (z ▷ x))) := fun x y z => (Eq.trans (((s28 (x) (y)).symm).symm) (Eq.trans (congrR ((x ▷ y)) (((s27 (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)))
  exact fun x y => (s36 (x) (y) (x))

theorem atomic_256_259 : Implies Eq256 Eq259 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hLD (x) (x) (y)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s24 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrL (x) (((s2 (x)).symm).symm)) ((s3 (x) (x)).symm)).symm)
  have s26 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s24 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  have s27 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => (Eq.trans (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (congrR (((x ▷ x) ▷ y)) (((s24 (x)).symm).symm)) ((hLD ((x ▷ x)) (y) (x)).symm))) (congrL ((y ▷ x)) ((s26 (x)).symm)))
  have s28 : ∀ x y : α, x = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrL (y) (((s26 (x)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  have s38 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s27 (y) (x)).symm).symm)) ((s27 ((x ▷ y)) (y)).symm)).symm)
  exact fun x y => ((Eq.trans ((s38 ((x ▷ y)) (x)).symm) ((s28 (x) (y)).symm)).symm)

theorem atomic_256_262 : Implies Eq256 Eq262 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hLD (x) (x) (y)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s24 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrL (x) (((s2 (x)).symm).symm)) ((s3 (x) (x)).symm)).symm)
  have s26 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s24 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  have s27 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => (Eq.trans (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (congrR (((x ▷ x) ▷ y)) (((s24 (x)).symm).symm)) ((hLD ((x ▷ x)) (y) (x)).symm))) (congrL ((y ▷ x)) ((s26 (x)).symm)))
  have s28 : ∀ x y : α, x = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrL (y) (((s26 (x)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  have s38 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s27 (y) (x)).symm).symm)) ((s27 ((x ▷ y)) (y)).symm)).symm)
  exact fun x y => ((Eq.trans (congrL (x) ((s38 (x) (y)).symm)) ((s28 (x) (y)).symm)).symm)

theorem atomic_257_25 : Implies Eq257 Eq25 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) ((x ▷ x))).symm)).symm)
  have s3 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans ((congrR ((x ▷ x)) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD ((x ▷ x)) (((x ▷ x) ▷ x)) (x)).symm).symm) ((hAx (x) (((x ▷ x) ▷ x))).symm))).symm)
  have s11 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans (Eq.trans (((hLD (x) (y) (y)).symm).symm) (s2 ((x ▷ y)))) ((s2 ((x ▷ y))).symm))
  have s21 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s3 ((x ▷ x))).symm).symm) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s23 : ∀ x y : α, x = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s21 (y)).symm)).symm) (Eq.trans ((congrL ((y ▷ y)) (congrL (y) ((s21 (x)).symm))).symm) (Eq.trans (((s11 (((x ▷ x) ▷ y)) (y)).symm).symm) (Eq.trans ((s21 ((((x ▷ x) ▷ y) ▷ y))).symm) ((hAx (x) (y)).symm))))).symm)
  exact fun x y => (s23 (x) (y))

theorem atomic_258_3 : Implies Eq258 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL ((((x ▷ x) ▷ x) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD (((x ▷ x) ▷ x)) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s3 : ∀ x y z : α, x = (x ▷ (y ▷ z)) := fun x y z => ((Eq.trans ((congrL ((y ▷ z)) ((s2 (x)).symm)).symm) (Eq.trans (((hLD ((x ▷ x)) (y) (z)).symm).symm) ((hAx (x) (y) (((x ▷ x) ▷ z))).symm))).symm)
  have s4 : ∀ x y : α, x = (x ▷ y) := fun x y => (Eq.trans (Eq.trans (((s3 (x) (y) (x)).symm).symm) (Eq.trans (((hAx ((x ▷ (y ▷ x))) (x) (x)).symm).symm) (Eq.trans ((hAx ((x ▷ (y ▷ x))) (x) (x)).symm) (hLD (x) (y) (x))))) ((s3 ((x ▷ y)) (x) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_259_2 : Implies Eq259 Eq2 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ (((x ▷ y) ▷ x) ▷ z)) = (((x ▷ y) ▷ x) ▷ (x ▷ z)) := fun x y z => (Eq.trans (congrL ((((x ▷ y) ▷ x) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (((x ▷ y) ▷ x)) (x) (z)).symm))
  have s12 : ∀ x y : α, (x ▷ x) = (((x ▷ y) ▷ x) ▷ (x ▷ x)) := fun x y => (Eq.trans (congrR (x) (((hAx (x) (y)).symm).symm)) (s4 (x) (y) (x)))
  have s16 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s12 (y) (x)).symm)).symm) (Eq.trans (congrR (x) ((s12 (y) (x)).symm)) (hLD (x) (y) (y))))
  have s17 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrL ((x ▷ y)) ((s12 (x) (x)).symm)).symm) (Eq.trans (congrL ((x ▷ y)) ((s12 (x) (x)).symm)) ((hLD (x) (x) (y)).symm))).symm)
  have s18 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s12 (x) (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s12 (x) (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s62 : ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((congrL (x) ((s18 (x) (y)).symm)).symm) (Eq.trans ((congrL (x) ((s16 ((x ▷ y)) (x)).symm)).symm) (Eq.trans (congrR ((((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ x))) (((hAx (x) (y)).symm).symm)) ((s17 (((x ▷ y) ▷ x)) (x)).symm)))) (congrR (((x ▷ y) ▷ x)) ((hAx (x) (y)).symm))) ((hAx (x) (y)).symm)).symm)
  have s66 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s62 (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  exact fun x => (s66 (x))

theorem atomic_259_103 : Implies Eq259 Eq103 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ (((x ▷ y) ▷ x) ▷ z)) = (((x ▷ y) ▷ x) ▷ (x ▷ z)) := fun x y z => (Eq.trans (congrL ((((x ▷ y) ▷ x) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (((x ▷ y) ▷ x)) (x) (z)).symm))
  have s12 : ∀ x y : α, (x ▷ x) = (((x ▷ y) ▷ x) ▷ (x ▷ x)) := fun x y => (Eq.trans (congrR (x) (((hAx (x) (y)).symm).symm)) (s4 (x) (y) (x)))
  have s16 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s12 (y) (x)).symm)).symm) (Eq.trans (congrR (x) ((s12 (y) (x)).symm)) (hLD (x) (y) (y))))
  have s17 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrL ((x ▷ y)) ((s12 (x) (x)).symm)).symm) (Eq.trans (congrL ((x ▷ y)) ((s12 (x) (x)).symm)) ((hLD (x) (x) (y)).symm))).symm)
  have s18 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s12 (x) (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s12 (x) (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s50 : ∀ x y z : α, (x ▷ ((y ▷ z) ▷ x)) = (((x ▷ y) ▷ (x ▷ z)) ▷ (x ▷ x)) := fun x y z => ((Eq.trans (congrL ((x ▷ x)) ((hLD (x) (y) (z)).symm)) ((s18 (x) ((y ▷ z))).symm)).symm)
  have s62 : ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((congrL (x) ((s18 (x) (y)).symm)).symm) (Eq.trans ((congrL (x) ((s16 ((x ▷ y)) (x)).symm)).symm) (Eq.trans (congrR ((((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ x))) (((hAx (x) (y)).symm).symm)) ((s17 (((x ▷ y) ▷ x)) (x)).symm)))) (congrR (((x ▷ y) ▷ x)) ((hAx (x) (y)).symm))) ((hAx (x) (y)).symm)).symm)
  have s65 : ∀ x y : α, (x ▷ x) = (x ▷ ((y ▷ x) ▷ x)) := fun x y => ((Eq.trans (Eq.trans (Eq.trans (((s50 (x) (y) (x)).symm).symm) (Eq.trans ((congrL ((x ▷ x)) ((s16 ((x ▷ y)) (x)).symm)).symm) (Eq.trans (congrR ((((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ x))) (((s12 (x) (y)).symm).symm)) ((s17 (((x ▷ y) ▷ x)) ((x ▷ x))).symm)))) (congrR (((x ▷ y) ▷ x)) ((s12 (x) (y)).symm))) ((s12 (x) (y)).symm)).symm)
  have s66 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s62 (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  exact fun x y => ((Eq.trans ((s65 (x) (y)).symm) ((s66 (x)).symm)).symm)

theorem atomic_259_207 : Implies Eq259 Eq207 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ (((x ▷ y) ▷ x) ▷ z)) = (((x ▷ y) ▷ x) ▷ (x ▷ z)) := fun x y z => (Eq.trans (congrL ((((x ▷ y) ▷ x) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (((x ▷ y) ▷ x)) (x) (z)).symm))
  have s12 : ∀ x y : α, (x ▷ x) = (((x ▷ y) ▷ x) ▷ (x ▷ x)) := fun x y => (Eq.trans (congrR (x) (((hAx (x) (y)).symm).symm)) (s4 (x) (y) (x)))
  have s16 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s12 (y) (x)).symm)).symm) (Eq.trans (congrR (x) ((s12 (y) (x)).symm)) (hLD (x) (y) (y))))
  have s17 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrL ((x ▷ y)) ((s12 (x) (x)).symm)).symm) (Eq.trans (congrL ((x ▷ y)) ((s12 (x) (x)).symm)) ((hLD (x) (x) (y)).symm))).symm)
  have s18 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s12 (x) (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s12 (x) (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s62 : ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((congrL (x) ((s18 (x) (y)).symm)).symm) (Eq.trans ((congrL (x) ((s16 ((x ▷ y)) (x)).symm)).symm) (Eq.trans (congrR ((((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ x))) (((hAx (x) (y)).symm).symm)) ((s17 (((x ▷ y) ▷ x)) (x)).symm)))) (congrR (((x ▷ y) ▷ x)) ((hAx (x) (y)).symm))) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s62 (x) (y))

theorem atomic_260_208 : Implies Eq260 Eq208 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, ((x ▷ y) ▷ x) = ((x ▷ ((x ▷ y) ▷ x)) ▷ y) := fun x y => ((Eq.trans (congrL (y) (congrL (((x ▷ y) ▷ x)) (((hAx (x) (y)).symm).symm))) ((hAx (((x ▷ y) ▷ x)) (y)).symm)).symm)
  have s10 : ∀ x : α, x = (((x ▷ x) ▷ x) ▷ ((x ▷ x) ▷ x)) := fun x => ((Eq.trans (congrL (((x ▷ x) ▷ x)) (((s2 (x) (x)).symm).symm)) ((hAx (x) (((x ▷ x) ▷ x))).symm)).symm)
  have s17 : ∀ x : α, x = ((x ▷ x) ▷ (x ▷ x)) := fun x => (Eq.trans (((s10 (x)).symm).symm) ((hLD ((x ▷ x)) (x) (x)).symm))
  have s20 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => (Eq.trans (((s17 (x)).symm).symm) ((hLD (x) (x) (x)).symm))
  have s24 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => (Eq.trans ((congrR (x) ((s10 (x)).symm)).symm) (Eq.trans (congrL ((((x ▷ x) ▷ x) ▷ ((x ▷ x) ▷ x))) (((s10 (x)).symm).symm)) ((s17 (((x ▷ x) ▷ x))).symm)))
  have s28 : ∀ x : α, x = (x ▷ x) := fun x => (Eq.trans (Eq.trans (((hAx (x) (x)).symm).symm) (Eq.trans (congrR (((x ▷ x) ▷ x)) (((s10 (x)).symm).symm)) ((s20 (((x ▷ x) ▷ x))).symm))) ((s24 (x)).symm))
  have s29 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s28 (x)).symm).symm)) ((hLD (x) (y) (x)).symm)).symm)
  have s31 : ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ y) := fun x y => ((Eq.trans (congrL (y) (((s29 (x) (y)).symm).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s31 (x) (y))

theorem atomic_261_3 : Implies Eq261 Eq3 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans (((hLD ((x ▷ y)) (x) (z)).symm).symm) ((hAx (x) (y) (((x ▷ y) ▷ z))).symm)).symm)
  have s5 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (Eq.trans (congrR (x) (((hAx (y) (x) (x)).symm).symm)) (hLD (x) (((y ▷ x) ▷ y)) (x))) ((s3 (x) (((y ▷ x) ▷ y)) (x)).symm)).symm)
  exact fun x y => (s5 (x) (y))

theorem atomic_262_2 : Implies Eq262 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s12 : ∀ x : α, x = (((x ▷ x) ▷ (x ▷ x)) ▷ x) := fun x => ((Eq.trans (congrL (x) (congrL ((x ▷ x)) (((s2 (x)).symm).symm))) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s22 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans ((congrL (x) ((s2 (x)).symm)).symm) (Eq.trans (congrL (x) (((hLD (x) (x) (x)).symm).symm)) ((s12 (x)).symm))).symm)
  have s23 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s22 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  exact fun x => (s23 (x))

theorem atomic_263_2 : Implies Eq263 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((x ▷ ((x ▷ y) ▷ y)) ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((hLD (x) ((x ▷ y)) (y)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s13 : ∀ x : α, x = (x ▷ x) := fun x => (Eq.trans (Eq.trans (((s2 (x) (x)).symm).symm) ((hLD (x) (((x ▷ x) ▷ x)) (x)).symm)) (congrR (x) ((hAx (x) (x)).symm)))
  exact fun x => (s13 (x))

theorem atomic_264_3 : Implies Eq264 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL ((((x ▷ x) ▷ x) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD (((x ▷ x) ▷ x)) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s8 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((hAx (x) (x) (((x ▷ x) ▷ x))).symm)).symm) (Eq.trans (congrL (y) ((s2 (((x ▷ x) ▷ x))).symm)) ((hAx (x) (x) (y)).symm))).symm)
  exact fun x y => (s8 (x) (y))

theorem atomic_265_161 : Implies Eq265 Eq161 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (x) (y) (z)).symm).symm)) ((hAx (x) (y) ((x ▷ z))).symm)).symm)
  have s7 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s2 (x) (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x)) (x)).symm)).symm)
  have s8 : ∀ x y : α, x = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((s7 ((x ▷ y))).symm).symm)) ((hAx (x) (y) ((x ▷ y))).symm)).symm)
  have s11 : ∀ x y z : α, (x ▷ y) = ((x ▷ z) ▷ (x ▷ y)) := fun x y z => ((Eq.trans (congrL ((x ▷ y)) (congrL (z) (((s8 (x) (y)).symm).symm))) ((hAx ((x ▷ y)) (x) (z)).symm)).symm)
  have s13 : ∀ x y z : α, (x ▷ y) = (x ▷ (z ▷ y)) := fun x y z => ((Eq.trans (Eq.trans (((s8 ((x ▷ (z ▷ y))) (x)).symm).symm) (Eq.trans ((s8 ((x ▷ (z ▷ y))) (x)).symm) (hLD (x) (z) (y)))) ((s11 (x) (y) (z)).symm)).symm)
  exact fun x y z => ((Eq.trans ((s13 ((x ▷ y)) (x) (z)).symm) ((s8 (x) (y)).symm)).symm)

theorem atomic_265_256 : Implies Eq265 Eq256 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_265_328 : Implies Eq265 Eq328 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (x) (y) (z)).symm).symm)) ((hAx (x) (y) ((x ▷ z))).symm)).symm)
  have s7 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s2 (x) (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x)) (x)).symm)).symm)
  have s8 : ∀ x y : α, x = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((s7 ((x ▷ y))).symm).symm)) ((hAx (x) (y) ((x ▷ y))).symm)).symm)
  have s11 : ∀ x y z : α, (x ▷ y) = ((x ▷ z) ▷ (x ▷ y)) := fun x y z => ((Eq.trans (congrL ((x ▷ y)) (congrL (z) (((s8 (x) (y)).symm).symm))) ((hAx ((x ▷ y)) (x) (z)).symm)).symm)
  have s13 : ∀ x y z : α, (x ▷ y) = (x ▷ (z ▷ y)) := fun x y z => ((Eq.trans (Eq.trans (((s8 ((x ▷ (z ▷ y))) (x)).symm).symm) (Eq.trans ((s8 ((x ▷ (z ▷ y))) (x)).symm) (hLD (x) (z) (y)))) ((s11 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s13 (x) (y) (z))

theorem atomic_266_3 : Implies Eq266 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ y) := fun x y z => ((Eq.trans (congrL (y) (((hLD (x) (y) (z)).symm).symm)) ((hAx (x) (y) ((x ▷ z))).symm)).symm)
  have s7 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((s2 ((x ▷ y)) (y) (x)).symm).symm) ((hAx (x) (y) ((y ▷ x))).symm)).symm)
  exact fun x y => (s7 (x) (y))

theorem atomic_267_3 : Implies Eq267 Eq3 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) ((x ▷ x)) (x)).symm).symm) (Eq.trans (congrL (x) (congrL (x) ((hLD (x) (y) (x)).symm))) ((hAx (x) ((y ▷ x)) (x)).symm))).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_268_3 : Implies Eq268 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) (x) ((((x ▷ y) ▷ x) ▷ x))).symm).symm) (Eq.trans ((hLD (((x ▷ y) ▷ x)) (x) (x)).symm) ((hAx (x) (y) (x) ((x ▷ x))).symm))).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_269_2 : Implies Eq269 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  exact fun x => (s2 (x))

theorem atomic_270_2 : Implies Eq270 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s8 : ∀ x : α, x = ((x ▷ x) ▷ (x ▷ x)) := fun x => ((Eq.trans ((hLD (x) (x) (x)).symm) ((s2 (x)).symm)).symm)
  have s16 : ∀ x : α, x = (x ▷ x) := fun x => (Eq.trans (((s2 (x)).symm).symm) (Eq.trans ((congrL ((x ▷ x)) ((s2 (x)).symm)).symm) (Eq.trans (congrL ((x ▷ x)) (congrL ((x ▷ x)) (((s8 (x)).symm).symm))) ((hAx ((x ▷ x)) ((x ▷ x))).symm))))
  exact fun x => (s16 (x))

theorem atomic_271_1 : Implies Eq271 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL ((((x ▷ x) ▷ x) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD (((x ▷ x) ▷ x)) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s8 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((hAx (x) (x) (((x ▷ x) ▷ x))).symm)).symm) (Eq.trans (congrL (y) ((s2 (((x ▷ x) ▷ x))).symm)) ((hAx (x) (x) (y)).symm))).symm)
  have s9 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s8 (x) (y)).symm).symm) (Eq.trans (((s8 ((x ▷ y)) (y)).symm).symm) (Eq.trans (((s2 (((x ▷ y) ▷ y))).symm).symm) ((hAx (y) (x) (((x ▷ y) ▷ y))).symm))))
  exact fun x y => (s9 (x) (y))

theorem atomic_272_2 : Implies Eq272 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((x ▷ ((y ▷ x) ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrL (((y ▷ x) ▷ y)) (((hAx (x) (y)).symm).symm))) ((hAx (x) (((y ▷ x) ▷ y))).symm)).symm)
  have s9 : ∀ x y z w : α, ((x ▷ y) ▷ (z ▷ (x ▷ w))) = (((x ▷ y) ▷ z) ▷ (x ▷ (y ▷ w))) := fun x y z w => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hLD (x) (y) (w)).symm).symm)) ((hLD ((x ▷ y)) (z) ((x ▷ w))).symm)).symm)
  have s10 : ∀ x y : α, (x ▷ ((y ▷ x) ▷ y)) = ((y ▷ x) ▷ y) := fun x y => (Eq.trans (congrL (((y ▷ x) ▷ y)) (((s2 (x) (y)).symm).symm)) ((hAx (((y ▷ x) ▷ y)) (x)).symm))
  have s11 : ∀ x y : α, x = (((x ▷ (y ▷ x)) ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) ((hLD (x) ((y ▷ x)) (y)).symm)) ((s2 (x) (y)).symm)).symm)
  have s18 : ∀ x y z : α, ((x ▷ (y ▷ z)) ▷ x) = (((x ▷ y) ▷ (x ▷ z)) ▷ x) := fun x y z => ((Eq.trans (Eq.trans (congrL (x) ((hLD (x) (y) (z)).symm)) ((s10 ((y ▷ z)) (x)).symm)) (s10 ((y ▷ z)) (x))).symm)
  have s20 : ∀ x : α, x = ((x ▷ (x ▷ (x ▷ x))) ▷ x) := fun x => ((Eq.trans (((s18 (x) (x) ((x ▷ x))).symm).symm) (Eq.trans ((congrL (x) ((s9 (x) (x) (x) (x)).symm)).symm) (Eq.trans (congrL (x) (congrL ((x ▷ (x ▷ x))) ((s10 (x) (x)).symm))) ((s11 (x) ((x ▷ x))).symm)))).symm)
  have s25 : ∀ x : α, x = ((x ▷ (x ▷ x)) ▷ x) := fun x => ((Eq.trans (Eq.trans (congrR ((x ▷ (x ▷ x))) (((s20 (x)).symm).symm)) (s10 ((x ▷ (x ▷ x))) (x))) ((s20 (x)).symm)).symm)
  have s30 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (Eq.trans (congrR ((x ▷ x)) (((s25 (x)).symm).symm)) (s10 ((x ▷ x)) (x))) ((s25 (x)).symm)).symm)
  have s31 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s30 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  exact fun x => (s31 (x))

theorem atomic_272_220 : Implies Eq272 Eq220 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((x ▷ ((y ▷ x) ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrL (((y ▷ x) ▷ y)) (((hAx (x) (y)).symm).symm))) ((hAx (x) (((y ▷ x) ▷ y))).symm)).symm)
  have s9 : ∀ x y z w : α, ((x ▷ y) ▷ (z ▷ (x ▷ w))) = (((x ▷ y) ▷ z) ▷ (x ▷ (y ▷ w))) := fun x y z w => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hLD (x) (y) (w)).symm).symm)) ((hLD ((x ▷ y)) (z) ((x ▷ w))).symm)).symm)
  have s10 : ∀ x y : α, (x ▷ ((y ▷ x) ▷ y)) = ((y ▷ x) ▷ y) := fun x y => (Eq.trans (congrL (((y ▷ x) ▷ y)) (((s2 (x) (y)).symm).symm)) ((hAx (((y ▷ x) ▷ y)) (x)).symm))
  have s11 : ∀ x y : α, x = (((x ▷ (y ▷ x)) ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) ((hLD (x) ((y ▷ x)) (y)).symm)) ((s2 (x) (y)).symm)).symm)
  have s18 : ∀ x y z : α, ((x ▷ (y ▷ z)) ▷ x) = (((x ▷ y) ▷ (x ▷ z)) ▷ x) := fun x y z => ((Eq.trans (Eq.trans (congrL (x) ((hLD (x) (y) (z)).symm)) ((s10 ((y ▷ z)) (x)).symm)) (s10 ((y ▷ z)) (x))).symm)
  have s20 : ∀ x : α, x = ((x ▷ (x ▷ (x ▷ x))) ▷ x) := fun x => ((Eq.trans (((s18 (x) (x) ((x ▷ x))).symm).symm) (Eq.trans ((congrL (x) ((s9 (x) (x) (x) (x)).symm)).symm) (Eq.trans (congrL (x) (congrL ((x ▷ (x ▷ x))) ((s10 (x) (x)).symm))) ((s11 (x) ((x ▷ x))).symm)))).symm)
  have s25 : ∀ x : α, x = ((x ▷ (x ▷ x)) ▷ x) := fun x => ((Eq.trans (Eq.trans (congrR ((x ▷ (x ▷ x))) (((s20 (x)).symm).symm)) (s10 ((x ▷ (x ▷ x))) (x))) ((s20 (x)).symm)).symm)
  have s30 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (Eq.trans (congrR ((x ▷ x)) (((s25 (x)).symm).symm)) (s10 ((x ▷ x)) (x))) ((s25 (x)).symm)).symm)
  have s31 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s30 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  have s32 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (Eq.trans ((congrL (x) (congrL (y) ((s31 (x)).symm))).symm) (Eq.trans (congrR (((x ▷ x) ▷ y)) (((s30 (x)).symm).symm)) ((hLD ((x ▷ x)) (y) (x)).symm))) (congrL ((y ▷ x)) ((s31 (x)).symm))).symm)
  have s34 : ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((s32 (y) (x)).symm).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s34 (x) (y))

theorem atomic_273_117 : Implies Eq273 Eq117 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = ((((z ▷ x) ▷ (z ▷ y)) ▷ z) ▷ z) := fun x y z => ((Eq.trans (congrL (z) (congrL (z) ((hLD (z) (x) (y)).symm))) ((hAx ((x ▷ y)) (z)).symm)).symm)
  have s3 : ∀ x y z : α, (x ▷ y) = ((x ▷ ((z ▷ y) ▷ z)) ▷ (x ▷ z)) := fun x y z => (Eq.trans (congrR (x) (((hAx (y) (z)).symm).symm)) (hLD (x) (((z ▷ y) ▷ z)) (z)))
  have s4 : ∀ x y z : α, (x ▷ (((y ▷ x) ▷ y) ▷ z)) = (((y ▷ x) ▷ y) ▷ (y ▷ z)) := fun x y z => (Eq.trans (congrL ((((y ▷ x) ▷ y) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (((y ▷ x) ▷ y)) (y) (z)).symm))
  have s8 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s12 : ∀ x y : α, (x ▷ x) = (((y ▷ x) ▷ y) ▷ (y ▷ y)) := fun x y => (Eq.trans (congrR (x) (((hAx (x) (y)).symm).symm)) (s4 (x) (y) (y)))
  have s15 : ∀ x : α, x = ((x ▷ x) ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((s12 (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s17 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s12 (y) (x)).symm)).symm) (Eq.trans (congrR (x) ((s12 (y) (x)).symm)) (hLD (x) (y) (y))))
  have s19 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s12 (x) (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s12 (x) (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s22 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ (y ▷ y))) := fun x y => ((Eq.trans (((s8 (x) (y) (y) (y)).symm).symm) (Eq.trans (congrL ((x ▷ (y ▷ y))) (congrR (x) (((s12 (y) (y)).symm).symm))) ((s3 (x) (y) ((y ▷ y))).symm))).symm)
  have s25 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (Eq.trans (Eq.trans (congrR (x) (((s12 (x) (x)).symm).symm)) (s4 (x) (x) ((x ▷ x)))) ((s22 (((x ▷ x) ▷ x)) (x)).symm)) ((hAx (x) (x)).symm)).symm)
  have s28 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ ((x ▷ x) ▷ y)) := fun x y => (Eq.trans (congrL ((x ▷ y)) (((s25 (x)).symm).symm)) ((hLD (x) ((x ▷ x)) (y)).symm))
  have s30 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => (Eq.trans (((hAx ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) (congrL (x) (congrL ((x ▷ y)) (((s25 (x)).symm).symm)))) ((s2 ((x ▷ x)) (y) (x)).symm)))
  have s31 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans ((congrL (y) ((hAx (x) (y)).symm)).symm) (Eq.trans (congrL (y) (congrL (y) (congrR ((y ▷ x)) (((s25 (y)).symm).symm)))) ((s2 (x) ((y ▷ y)) (y)).symm)))
  have s35 : ∀ x : α, x = (x ▷ x) := fun x => (Eq.trans (((s25 (x)).symm).symm) (Eq.trans (((s28 (x) (x)).symm).symm) (Eq.trans (((s19 (x) ((x ▷ x))).symm).symm) (Eq.trans (congrL ((x ▷ x)) (congrL ((x ▷ x)) (((s15 (x)).symm).symm))) ((hAx ((x ▷ x)) ((x ▷ x))).symm)))))
  have s40 : ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((s19 (y) (x)).symm)).symm) (Eq.trans (((s31 (((y ▷ x) ▷ (y ▷ y))) (y)).symm).symm) (Eq.trans (congrL ((y ▷ y)) (congrL ((y ▷ y)) (((s30 (y) (x)).symm).symm))) ((hAx (x) ((y ▷ y))).symm)))).symm)
  have s49 : ∀ x y : α, x = (y ▷ ((x ▷ y) ▷ y)) := fun x y => ((Eq.trans (((s19 (y) ((x ▷ y))).symm).symm) (Eq.trans (((s17 ((y ▷ (x ▷ y))) (y)).symm).symm) (Eq.trans ((s35 (((y ▷ (x ▷ y)) ▷ y))).symm) ((s40 (x) (y)).symm)))).symm)
  exact fun x y => (s49 (x) (y))

theorem atomic_274_1 : Implies Eq274 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = ((y ▷ x) ▷ (y ▷ z)) := fun x y z => ((Eq.trans (((hLD ((y ▷ x)) (y) (z)).symm).symm) ((hAx (x) (y) (((y ▷ x) ▷ z))).symm)).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (((hAx (x) (x) ((y ▷ x))).symm).symm) (hLD (((x ▷ x) ▷ x)) (y) (x))) ((s3 (y) (((x ▷ x) ▷ x)) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_275_4 : Implies Eq275 Eq4 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((y ▷ (x ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (y) (x) (z)).symm).symm)) ((hAx (x) (y) ((y ▷ z))).symm)).symm)
  have s8 : ∀ x y z w : α, (x ▷ y) = ((z ▷ (x ▷ (y ▷ w))) ▷ (x ▷ y)) := fun x y z w => ((Eq.trans (congrL ((x ▷ y)) (congrR (z) (((hLD (x) (y) (w)).symm).symm))) ((s2 ((x ▷ y)) (z) ((x ▷ w))).symm)).symm)
  have s9 : ∀ x y z : α, (x ▷ (y ▷ z)) = ((x ▷ y) ▷ (x ▷ (y ▷ z))) := fun x y z => ((Eq.trans (congrL ((x ▷ (y ▷ z))) (((s8 (x) (y) (x) (z)).symm).symm)) ((hAx ((x ▷ (y ▷ z))) (x) ((x ▷ y))).symm)).symm)
  have s15 : ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((s9 (x) (y) (z)).symm).symm)) ((s2 (x) ((x ▷ y)) ((y ▷ z))).symm)).symm)
  have s17 : ∀ x y z : α, (x ▷ y) = (z ▷ (x ▷ y)) := fun x y z => ((Eq.trans (congrL ((x ▷ y)) (((s15 (z) (x) (y)).symm).symm)) ((hAx ((x ▷ y)) (z) (z)).symm)).symm)
  have s18 : ∀ x y z : α, x = ((y ▷ z) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((s17 (y) (z) ((x ▷ x))).symm).symm)) ((hAx (x) (x) ((y ▷ z))).symm)).symm)
  have s20 : ∀ x y : α, x = (y ▷ x) := fun x y => (Eq.trans (((s18 (x) (x) (x)).symm).symm) (Eq.trans (((s17 ((x ▷ x)) (x) (((x ▷ x) ▷ y))).symm).symm) (Eq.trans ((hLD ((x ▷ x)) (y) (x)).symm) ((s18 ((y ▷ x)) (x) (x)).symm))))
  exact fun x y => (s20 (x) (y))

theorem atomic_276_1 : Implies Eq276 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((y ▷ (x ▷ z)) ▷ y) := fun x y z => ((Eq.trans (congrL (y) (((hLD (y) (x) (z)).symm).symm)) ((hAx (x) (y) ((y ▷ z))).symm)).symm)
  have s8 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((s2 ((x ▷ y)) (x) ((x ▷ x))).symm).symm) (Eq.trans (congrL (x) (congrR (x) ((hLD (x) (y) (x)).symm))) ((s2 (x) (x) ((y ▷ x))).symm))).symm)
  have s9 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s8 (x) ((y ▷ x))).symm).symm) (Eq.trans (((s2 ((x ▷ (y ▷ x))) (x) (x)).symm).symm) (Eq.trans (((s8 (((x ▷ ((x ▷ (y ▷ x)) ▷ x)) ▷ x)) (x)).symm).symm) (Eq.trans (congrL (x) ((s2 ((x ▷ (y ▷ x))) (x) (x)).symm)) ((s2 (y) (x) (x)).symm)))))
  exact fun x y => (s9 (x) (y))

theorem atomic_277_1 : Implies Eq277 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hAx (y) (x) (x)).symm).symm)) ((hAx (x) ((x ▷ y)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) ((x ▷ ((x ▷ y) ▷ x)))).symm).symm) (Eq.trans (congrL (x) ((s2 (((x ▷ y) ▷ x)) (x)).symm)) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s3 (x) (y))

theorem atomic_278_1 : Implies Eq278 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) ((x ▷ ((x ▷ y) ▷ x))) (x) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx (((x ▷ y) ▷ x)) (x) (x) (x)).symm)) ((hAx (y) (x) (x) (x)).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_279_27 : Implies Eq279 Eq27 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx ((x ▷ x)) (x)).symm).symm)) ((hAx ((x ▷ x)) ((x ▷ x))).symm)).symm)
  have s13 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s2 (y)).symm)).symm) (Eq.trans (congrR (x) ((s2 (y)).symm)) (hLD (x) (y) (y))))
  have s14 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrL ((x ▷ y)) ((s2 (x)).symm)).symm) (Eq.trans (congrL ((x ▷ y)) ((s2 (x)).symm)) ((hLD (x) (x) (y)).symm))).symm)
  have s45 : ∀ x y : α, x = (((y ▷ y) ▷ (x ▷ x)) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((congrL (x) ((s13 ((y ▷ y)) (x)).symm)).symm) (Eq.trans (congrR ((((y ▷ y) ▷ x) ▷ ((y ▷ y) ▷ x))) (((hAx (x) (y)).symm).symm)) ((s14 (((y ▷ y) ▷ x)) (x)).symm))) (congrR (((y ▷ y) ▷ x)) ((hAx (x) (y)).symm))) ((hAx (x) (y)).symm)).symm)
  have s51 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s45 (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s57 : ∀ x y : α, x = ((y ▷ x) ▷ x) := fun x y => ((Eq.trans ((congrL (x) (congrR (y) ((s51 (x)).symm))).symm) (Eq.trans ((congrL (x) (congrR (y) ((s2 (x)).symm))).symm) (Eq.trans ((congrL (x) (congrL (((x ▷ x) ▷ (x ▷ x))) ((s51 (y)).symm))).symm) (Eq.trans (congrL (x) (congrR ((y ▷ y)) ((s2 (x)).symm))) ((s45 (x) (y)).symm))))).symm)
  exact fun x y => (s57 (x) (y))

theorem atomic_280_13 : Implies Eq280 Eq13 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = ((x ▷ x) ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx ((x ▷ x)) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s15 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => (Eq.trans (((s2 (x)).symm).symm) ((hLD (x) (x) (x)).symm))
  have s18 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (Eq.trans (congrL (x) (((s15 ((x ▷ x))).symm).symm)) ((hAx (((x ▷ x) ▷ (x ▷ x))) (x)).symm)) ((s2 (x)).symm)).symm)
  have s22 : ∀ x : α, x = (x ▷ x) := fun x => (Eq.trans (((s18 (x)).symm).symm) (Eq.trans (congrR ((x ▷ x)) (((s2 (x)).symm).symm)) ((s15 ((x ▷ x))).symm)))
  have s23 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (congrL (y) (congrL (x) (((s22 (y)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  have s25 : ∀ x y : α, x = (y ▷ (x ▷ y)) := fun x y => (Eq.trans (((s23 (x) (y)).symm).symm) (Eq.trans (congrR ((y ▷ x)) (((s22 (y)).symm).symm)) ((hLD (y) (x) (y)).symm)))
  exact fun x y => (s25 (x) (y))

theorem atomic_281_1 : Implies Eq281 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL ((((x ▷ x) ▷ x) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD (((x ▷ x) ▷ x)) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((congrL ((x ▷ z)) ((s2 (y)).symm)).symm) (Eq.trans (((hLD ((y ▷ y)) (x) (z)).symm).symm) ((hAx (x) (y) (((y ▷ y) ▷ z))).symm))).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (((s3 (x) (y) (x)).symm).symm) (Eq.trans (((hAx ((y ▷ (x ▷ x))) (x) (x)).symm).symm) (Eq.trans ((hAx ((y ▷ (x ▷ x))) (x) (x)).symm) (hLD (y) (x) (x))))) ((s3 (y) ((y ▷ x)) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_282_4 : Implies Eq282 Eq4 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, ((x ▷ x) ▷ y) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans (((hLD ((x ▷ x)) (x) (y)).symm).symm) ((hAx (((x ▷ x) ▷ y)) (x)).symm)).symm)
  have s3 : ∀ x y z : α, x = (((y ▷ (z ▷ z)) ▷ (y ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (congrL ((y ▷ z)) (((hLD (y) (z) (z)).symm).symm))) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s9 : ∀ x y : α, x = (y ▷ x) := fun x y => ((Eq.trans ((congrL (x) ((hAx (y) (y)).symm)).symm) (Eq.trans ((congrL (x) (congrL (y) ((s2 (y) (y)).symm))).symm) (Eq.trans (congrL (x) (((hAx ((((y ▷ y) ▷ (y ▷ y)) ▷ y)) ((y ▷ y))).symm).symm)) ((s3 (x) (((y ▷ y) ▷ (y ▷ y))) (y)).symm)))).symm)
  exact fun x y => (s9 (x) (y))

theorem atomic_283_1 : Implies Eq283 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_284_1 : Implies Eq284 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_285_4 : Implies Eq285 Eq4 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e285_implies_e4 hAx

theorem atomic_286_1 : Implies Eq286 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_287_1 : Implies Eq287 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_288_1 : Implies Eq288 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_289_27 : Implies Eq289 Eq27 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e289_implies_e27 hAx

theorem atomic_290_1 : Implies Eq290 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z w : α, x = (((y ▷ (z ▷ w)) ▷ x) ▷ (y ▷ z)) := fun x y z w => ((Eq.trans (congrL ((y ▷ z)) (congrL (x) (((hLD (y) (z) (w)).symm).symm))) ((hAx (x) ((y ▷ z)) ((y ▷ w))).symm)).symm)
  have s9 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans ((congrR ((y ▷ x)) ((hAx (y) (x) ((x ▷ x))).symm)).symm) (Eq.trans (congrL ((((x ▷ (x ▷ x)) ▷ y) ▷ x)) (congrL (x) (((s3 (y) (x) (x) (x)).symm).symm))) ((s3 (x) (((x ▷ (x ▷ x)) ▷ y)) (x) (x)).symm))).symm)
  have s10 : ∀ x y : α, x = (y ▷ x) := fun x y => ((Eq.trans (congrL (x) (((s9 (y) (x)).symm).symm)) ((hAx (x) (x) (y)).symm)).symm)
  have s11 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s10 (x) (x)).symm).symm) (Eq.trans (((s10 ((x ▷ x)) ((x ▷ y))).symm).symm) (Eq.trans (congrL ((x ▷ x)) (congrL (y) (((s9 (x) (x)).symm).symm))) ((hAx (y) ((x ▷ x)) (x)).symm))))
  exact fun x y => (s11 (x) (y))

theorem atomic_291_1 : Implies Eq291 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, x = (((y ▷ (z ▷ w)) ▷ x) ▷ (y ▷ w)) := fun x y z w => ((Eq.trans (congrL ((y ▷ w)) (congrL (x) (((hLD (y) (z) (w)).symm).symm))) ((hAx (x) ((y ▷ z)) ((y ▷ w))).symm)).symm)
  have s7 : ∀ x y z w : α, x = ((y ▷ x) ▷ (z ▷ w)) := fun x y z w => ((Eq.trans (congrL ((z ▷ w)) (congrL (x) (((s2 (y) (z) (x) (w)).symm).symm))) ((hAx (x) (((z ▷ (x ▷ w)) ▷ y)) ((z ▷ w))).symm)).symm)
  have s8 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans ((congrL (y) (congrL (x) ((s7 (y) ((x ▷ x)) (x) (x)).symm))).symm) (Eq.trans (congrR (((((x ▷ x) ▷ y) ▷ (x ▷ x)) ▷ x)) (((hAx (y) (x) (x)).symm).symm)) ((s2 (x) (((x ▷ x) ▷ y)) (x) (x)).symm))).symm)
  have s11 : ∀ x y z : α, x = ((y ▷ x) ▷ z) := fun x y z => ((Eq.trans (congrL (z) (congrL (x) (((s8 (y) (z)).symm).symm))) ((hAx (x) ((z ▷ y)) (z)).symm)).symm)
  have s12 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s11 (x) (((x ▷ x) ▷ (x ▷ y))) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx ((x ▷ y)) (x) (x)).symm)) ((s8 (y) (x)).symm)))
  exact fun x y => (s12 (x) (y))

theorem atomic_292_1 : Implies Eq292 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) ((x ▷ x)) (((x ▷ x) ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx (((x ▷ x) ▷ y)) (x) (x) (x)).symm)) ((hAx (y) (x) (x) (x)).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_293_4 : Implies Eq293 Eq4 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, x = ((((y ▷ z) ▷ (y ▷ w)) ▷ y) ▷ x) := fun x y z w => ((Eq.trans (congrL (x) (congrL (y) ((hLD (y) (z) (w)).symm))) ((hAx (x) (y) ((z ▷ w))).symm)).symm)
  have s3 : ∀ x y z w : α, x = (((y ▷ (z ▷ w)) ▷ (y ▷ z)) ▷ x) := fun x y z w => ((Eq.trans (congrL (x) (congrL ((y ▷ z)) (((hLD (y) (z) (w)).symm).symm))) ((hAx (x) ((y ▷ z)) ((y ▷ w))).symm)).symm)
  have s8 : ∀ x y z w : α, x = ((y ▷ (z ▷ w)) ▷ x) := fun x y z w => ((Eq.trans (congrL (x) (((s3 ((y ▷ (z ▷ w))) (y) (z) (w)).symm).symm)) ((hAx (x) ((y ▷ (z ▷ w))) ((y ▷ z))).symm)).symm)
  have s9 : ∀ x y : α, x = (y ▷ x) := fun x y => ((Eq.trans ((congrL (x) ((s8 (y) (((y ▷ x) ▷ y)) ((y ▷ x)) (x)).symm)).symm) (Eq.trans (congrL (x) (congrL (y) ((hLD ((y ▷ x)) (y) (x)).symm))) ((s2 (x) (y) (x) (x)).symm))).symm)
  exact fun x y => (s9 (x) (y))

theorem atomic_294_1 : Implies Eq294 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_295_1 : Implies Eq295 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_296_1 : Implies Eq296 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_297_4 : Implies Eq297 Eq4 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z w : α, x = (((y ▷ (z ▷ w)) ▷ (y ▷ w)) ▷ x) := fun x y z w => ((Eq.trans (congrL (x) (congrL ((y ▷ w)) (((hLD (y) (z) (w)).symm).symm))) ((hAx (x) ((y ▷ z)) ((y ▷ w))).symm)).symm)
  have s10 : ∀ x y z : α, x = ((y ▷ z) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((s3 ((y ▷ z)) (y) (x) (z)).symm).symm)) ((hAx (x) ((y ▷ (x ▷ z))) ((y ▷ z))).symm)).symm)
  have s11 : ∀ x y : α, x = (y ▷ x) := fun x y => (Eq.trans (((s10 (x) (x) (x)).symm).symm) (Eq.trans (((s10 (((x ▷ x) ▷ x)) ((x ▷ x)) (y)).symm).symm) (Eq.trans ((hLD ((x ▷ x)) (y) (x)).symm) ((s10 ((y ▷ x)) (x) (x)).symm))))
  exact fun x y => (s11 (x) (y))

theorem atomic_298_1 : Implies Eq298 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_299_1 : Implies Eq299 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_300_1 : Implies Eq300 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_301_4 : Implies Eq301 Eq4 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ x) := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) (Eq.trans (((hAx ((((x ▷ x) ▷ x) ▷ x)) ((x ▷ x)) (x) (y)).symm).symm) (Eq.trans ((hLD (((x ▷ x) ▷ x)) (y) (x)).symm) ((hAx ((y ▷ x)) (x) (x) (x)).symm))))
  exact fun x y => (s2 (x) (y))

theorem atomic_302_1 : Implies Eq302 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_303_1 : Implies Eq303 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_304_1 : Implies Eq304 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_305_1 : Implies Eq305 Eq1 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans (hAx (x) (x) (x) (x) (x)) ((hAx (y) (x) (x) (x) (x)).symm))

theorem atomic_306_0 : Implies Eq306 Eq0 := by
  intro α _ hLD hAx
  exact fun x => rfl

theorem atomic_307_306 : Implies Eq307 Eq306 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_308_306 : Implies Eq308 Eq306 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_309_308 : Implies Eq309 Eq308 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((hLD (x) (y) (y)).symm) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x y : α, (x ▷ x) = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (Eq.trans (((hLD (x) (y) (x)).symm).symm) ((hAx ((x ▷ y)) (x)).symm)) ((s3 (x) (y)).symm)).symm)
  exact fun x y => (s4 (x) (y))

theorem atomic_310_307 : Implies Eq310 Eq307 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_310_309 : Implies Eq310 Eq309 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_311_308 : Implies Eq311 Eq308 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ x) = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (((hLD (x) (y) (x)).symm).symm) ((hAx (x) ((x ▷ y))).symm)).symm)
  exact fun x y => (s4 (x) (y))

theorem atomic_312_306 : Implies Eq312 Eq306 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_313_39 : Implies Eq313 Eq39 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x) ((y ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (x) (y)).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_313_310 : Implies Eq313 Eq310 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x) ((y ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (x) (y)).symm)))
  exact fun x y z => (Eq.trans (s2 (x) (y)) (((hAx (y) (x) (z)).symm).symm))

theorem atomic_313_316 : Implies Eq313 Eq316 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x) ((y ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (x) (y)).symm)))
  exact fun x y z => (Eq.trans (s2 (x) (y)) (((hAx (y) (y) (z)).symm).symm))

theorem atomic_313_317 : Implies Eq313 Eq317 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x) ((y ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (x) (y)).symm)))
  exact fun x y z => (Eq.trans (s2 (x) (z)) (((hAx (z) (y) (x)).symm).symm))

theorem atomic_313_320 : Implies Eq313 Eq320 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x) ((y ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (x) (y)).symm)))
  exact fun x y z w => (Eq.trans (s2 (x) (z)) (((hAx (z) (y) (w)).symm).symm))

theorem atomic_314_306 : Implies Eq314 Eq306 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_315_39 : Implies Eq315 Eq39 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomicFin_316_313 : FinImplies Eq316 Eq313 := by
  intro n _ hLD hAx
  exact SelfDistributive.FiniteZeropotent.jezek_finite_e316_implies_e313 hLD hAx

theorem atomic_317_311 : Implies Eq317 Eq311 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_317_314 : Implies Eq317 Eq314 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_318_39 : Implies Eq318 Eq39 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_319_39 : Implies Eq319 Eq39 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_320_313 : Implies Eq320 Eq313 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (y) (x) (z))

theorem atomic_321_37 : Implies Eq321 Eq37 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (x) (z)).symm))
  exact fun x y => (s3 (x) (x) (y))

theorem atomic_322_306 : Implies Eq322 Eq306 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_323_37 : Implies Eq323 Eq37 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  exact fun x y => (s3 (x) (x) (y))

theorem atomic_324_325 : Implies Eq324 Eq325 := by
  intro α _ hLD hAx
  have s5 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans ((congrR (x) ((hAx (y) (x)).symm)).symm) (Eq.trans (((hLD (x) (y) ((x ▷ y))).symm).symm) ((hAx ((x ▷ y)) (x)).symm))))
  have s17 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (congrL ((x ▷ y)) (((s5 (x) (y)).symm).symm)) ((s5 ((x ▷ y)) (x)).symm)) ((s5 (x) (y)).symm)).symm)
  have s22 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (((s17 (x) (y)).symm).symm) ((hLD (x) (y) (y)).symm))
  exact fun x y => (s22 (x) (y))

theorem atomic_324_376 : Implies Eq324 Eq376 := by
  intro α _ hLD hAx
  have s5 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans ((congrR (x) ((hAx (y) (x)).symm)).symm) (Eq.trans (((hLD (x) (y) ((x ▷ y))).symm).symm) ((hAx ((x ▷ y)) (x)).symm))))
  exact fun x y => (s5 (x) (y))

theorem atomic_325_306 : Implies Eq325 Eq306 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_325_358 : Implies Eq325 Eq358 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((hLD (x) (y) (y)).symm) ((hAx (x) (y)).symm)).symm)
  have s14 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => (Eq.trans (((s3 (x) (x)).symm).symm) ((hAx ((x ▷ x)) (x)).symm))
  exact fun x => (s14 (x))

theorem atomic_326_307 : Implies Eq326 Eq307 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_326_324 : Implies Eq326 Eq324 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_327_37 : Implies Eq327 Eq37 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  exact fun x y => (s2 (x) (x) (y))

theorem atomic_328_308 : Implies Eq328 Eq308 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_328_322 : Implies Eq328 Eq322 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_328_325 : Implies Eq328 Eq325 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_328_380 : Implies Eq328 Eq380 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = ((x ▷ z) ▷ y) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans (((hAx ((x ▷ z)) (y) (x)).symm).symm) (Eq.trans ((hLD (x) (z) (y)).symm) (hAx (x) ((z ▷ y)) (x)))) ((hAx (x) ((z ▷ y)) (x)).symm)) ((hAx (x) (y) (z)).symm)).symm)
  exact fun x y z => (s2 (x) (y) (z))

theorem atomic_329_37 : Implies Eq329 Eq37 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  exact fun x y => (s2 (x) (x) (y))

theorem atomic_330_37 : Implies Eq330 Eq37 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (x) (y) (x) (x)).symm))

theorem atomic_331_42 : Implies Eq331 Eq42 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans ((congrR (y) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm))))
  have s12 : ∀ x y : α, (x ▷ y) = (y ▷ x) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (((hAx (y) ((x ▷ x))).symm).symm) (Eq.trans ((s2 (x) ((y ▷ y))).symm) ((hAx (y) (x)).symm))))
  exact fun x y => (s12 (x) (y))

theorem atomic_331_325 : Implies Eq331 Eq325 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans ((congrR (y) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm))))
  have s12 : ∀ x y : α, (x ▷ y) = (y ▷ x) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (((hAx (y) ((x ▷ x))).symm).symm) (Eq.trans ((s2 (x) ((y ▷ y))).symm) ((hAx (y) (x)).symm))))
  exact fun x y => (Eq.trans (s12 (x) (y)) (((hAx (y) (x)).symm).symm))

theorem atomic_331_374 : Implies Eq331 Eq374 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans ((congrR (y) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm))))
  exact fun x y => (s2 (x) (y))

theorem atomic_331_386 : Implies Eq331 Eq386 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans ((congrR (y) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm))))
  have s12 : ∀ x y : α, (x ▷ y) = (y ▷ x) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (((hAx (y) ((x ▷ x))).symm).symm) (Eq.trans ((s2 (x) ((y ▷ y))).symm) ((hAx (y) (x)).symm))))
  exact fun x y => (Eq.trans (s12 (x) (y)) (((s2 (y) (x)).symm).symm))

theorem atomic_332_325 : Implies Eq332 Eq325 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (congrR ((x ▷ y)) (((hAx (x) (y)).symm).symm)) ((hAx (y) ((x ▷ y))).symm)) ((hAx (x) (y)).symm)).symm)
  have s14 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (((s2 (x) (y)).symm).symm) ((hLD (x) (y) (y)).symm))
  exact fun x y => (s14 (x) (y))

theorem atomic_332_374 : Implies Eq332 Eq374 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (congrR ((x ▷ y)) (((hAx (x) (y)).symm).symm)) ((hAx (y) ((x ▷ y))).symm)) ((hAx (x) (y)).symm)).symm)
  have s14 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (((s2 (x) (y)).symm).symm) ((hLD (x) (y) (y)).symm))
  have s17 : ∀ x y : α, (x ▷ y) = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (Eq.trans (((s14 ((y ▷ x)) (y)).symm).symm) ((hLD (y) (x) (y)).symm)) ((hAx (x) (y)).symm)).symm)
  have s22 : ∀ x y z : α, ((x ▷ y) ▷ z) = (((z ▷ x) ▷ (z ▷ y)) ▷ z) := fun x y z => ((Eq.trans (congrL (z) ((hLD (z) (x) (y)).symm)) ((s17 ((x ▷ y)) (z)).symm)).symm)
  have s23 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (((s22 (x) (x) (y)).symm).symm) (Eq.trans (congrL (y) ((s2 (y) (x)).symm)) ((s17 (x) (y)).symm))).symm)
  exact fun x y => (s23 (x) (y))

theorem atomic_332_384 : Implies Eq332 Eq384 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (congrR ((x ▷ y)) (((hAx (x) (y)).symm).symm)) ((hAx (y) ((x ▷ y))).symm)) ((hAx (x) (y)).symm)).symm)
  have s14 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (((s2 (x) (y)).symm).symm) ((hLD (x) (y) (y)).symm))
  have s17 : ∀ x y : α, (x ▷ y) = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (Eq.trans (((s14 ((y ▷ x)) (y)).symm).symm) ((hLD (y) (x) (y)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s17 (x) (y))

theorem atomic_333_40 : Implies Eq333 Eq40 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => (Eq.trans (Eq.trans (Eq.trans (((hAx (x) (x) (y)).symm).symm) (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans ((hLD (x) (y) (x)).symm) (hAx (x) ((y ▷ x)) (x))))) ((hAx (x) ((y ▷ x)) (x)).symm)) ((hAx (y) (x) (x)).symm))
  have s7 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (Eq.trans (Eq.trans (((hAx (x) (x) (x)).symm).symm) (Eq.trans (((hAx (x) ((x ▷ x)) (x)).symm).symm) (Eq.trans (((s3 ((x ▷ x)) (y)).symm).symm) (hLD (y) (x) (x))))) ((hAx (y) ((y ▷ x)) (x)).symm)) ((hAx (y) (y) (x)).symm))
  have s8 : ∀ x y z : α, (x ▷ x) = (y ▷ z) := fun x y z => (Eq.trans (Eq.trans ((s7 ((z ▷ y)) (x)).symm) ((hLD (z) (y) (y)).symm)) ((hAx (y) (z) (y)).symm))
  exact fun x y z => (s8 (x) (y) (z))

theorem atomic_334_325 : Implies Eq334 Eq325 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (congrR (x) (((hAx (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (x)).symm))
  have s3 : ∀ x y : α, (x ▷ y) = ((y ▷ y) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s12 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans ((s2 (x) (x)).symm) ((hAx (x) (x)).symm)).symm)
  have s33 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (Eq.trans (((hAx (x) ((y ▷ y))).symm).symm) (Eq.trans (congrL (((y ▷ y) ▷ x)) (((s12 (y)).symm).symm)) ((hLD ((y ▷ y)) (y) (x)).symm))) ((s3 (x) (y)).symm)).symm)
  exact fun x y => (s33 (x) (y))

theorem atomic_334_374 : Implies Eq334 Eq374 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (congrR (x) (((hAx (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (x)).symm))
  have s3 : ∀ x y : α, (x ▷ y) = ((y ▷ y) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x y z : α, (x ▷ ((x ▷ y) ▷ (x ▷ z))) = ((y ▷ z) ▷ x) := fun x y z => (Eq.trans (congrR (x) ((hLD (x) (y) (z)).symm)) ((hAx ((y ▷ z)) (x)).symm))
  have s12 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans ((s2 (x) (x)).symm) ((hAx (x) (x)).symm)).symm)
  have s33 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (Eq.trans (((hAx (x) ((y ▷ y))).symm).symm) (Eq.trans (congrL (((y ▷ y) ▷ x)) (((s12 (y)).symm).symm)) ((hLD ((y ▷ y)) (y) (x)).symm))) ((s3 (x) (y)).symm)).symm)
  have s35 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans ((s4 (y) (x) (x)).symm) (Eq.trans ((s33 (y) ((y ▷ x))).symm) ((hAx (x) (y)).symm))).symm)
  exact fun x y => (s35 (x) (y))

theorem atomic_335_38 : Implies Eq335 Eq38 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  exact fun x y => (s4 (x) (x) (y))

theorem atomic_335_317 : Implies Eq335 Eq317 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  have s5 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y)) := fun x y z => ((Eq.trans ((s4 (y) ((y ▷ y)) (z)).symm) ((hAx (x) (y)).symm)).symm)
  have s26 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ (y ▷ y))) := fun x y z => ((Eq.trans (congrR (z) ((hAx (y) (y)).symm)) ((s5 (x) (y) (z)).symm)).symm)
  have s108 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ y)) := fun x y z w => ((Eq.trans (congrR (z) (((hAx (w) (y)).symm).symm)) ((s26 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s108 (x) (x) (y) (z))

theorem atomic_335_328 : Implies Eq335 Eq328 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  have s5 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y)) := fun x y z => ((Eq.trans ((s4 (y) ((y ▷ y)) (z)).symm) ((hAx (x) (y)).symm)).symm)
  have s26 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ (y ▷ y))) := fun x y z => ((Eq.trans (congrR (z) ((hAx (y) (y)).symm)) ((s5 (x) (y) (z)).symm)).symm)
  have s108 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ y)) := fun x y z w => ((Eq.trans (congrR (z) (((hAx (w) (y)).symm).symm)) ((s26 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s108 (x) (y) (x) (z))

theorem atomic_335_332 : Implies Eq335 Eq332 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  have s6 : ∀ x y z : α, (x ▷ y) = (y ▷ (z ▷ y)) := fun x y z => ((Eq.trans (congrR (y) ((s4 (y) (y) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s6 (x) (y) (x))

theorem atomic_335_338 : Implies Eq335 Eq338 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  have s6 : ∀ x y z : α, (x ▷ y) = (y ▷ (z ▷ y)) := fun x y z => ((Eq.trans (congrR (y) ((s4 (y) (y) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s6 (x) (y) (z))

theorem atomic_335_342 : Implies Eq335 Eq342 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  have s5 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y)) := fun x y z => ((Eq.trans ((s4 (y) ((y ▷ y)) (z)).symm) ((hAx (x) (y)).symm)).symm)
  have s26 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ (y ▷ y))) := fun x y z => ((Eq.trans (congrR (z) ((hAx (y) (y)).symm)) ((s5 (x) (y) (z)).symm)).symm)
  have s108 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ y)) := fun x y z w => ((Eq.trans (congrR (z) (((hAx (w) (y)).symm).symm)) ((s26 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s108 (x) (y) (z) (x))

theorem atomic_335_346 : Implies Eq335 Eq346 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  have s5 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y)) := fun x y z => ((Eq.trans ((s4 (y) ((y ▷ y)) (z)).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s5 (x) (y) (z))

theorem atomic_335_350 : Implies Eq335 Eq350 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  have s5 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y)) := fun x y z => ((Eq.trans ((s4 (y) ((y ▷ y)) (z)).symm) ((hAx (x) (y)).symm)).symm)
  have s26 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ (y ▷ y))) := fun x y z => ((Eq.trans (congrR (z) ((hAx (y) (y)).symm)) ((s5 (x) (y) (z)).symm)).symm)
  have s108 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ y)) := fun x y z w => ((Eq.trans (congrR (z) (((hAx (w) (y)).symm).symm)) ((s26 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s108 (x) (y) (z) (z))

theorem atomic_335_354 : Implies Eq335 Eq354 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  have s5 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y)) := fun x y z => ((Eq.trans ((s4 (y) ((y ▷ y)) (z)).symm) ((hAx (x) (y)).symm)).symm)
  have s26 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ (y ▷ y))) := fun x y z => ((Eq.trans (congrR (z) ((hAx (y) (y)).symm)) ((s5 (x) (y) (z)).symm)).symm)
  have s108 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ y)) := fun x y z w => ((Eq.trans (congrR (z) (((hAx (w) (y)).symm).symm)) ((s26 (x) (y) (z)).symm)).symm)
  exact fun x y z w => (s108 (x) (y) (z) (w))

theorem atomic_336_40 : Implies Eq336 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (y) (x)).symm))
  have s3 : ∀ x y z : α, (x ▷ y) = (y ▷ (z ▷ y)) := fun x y z => ((Eq.trans (congrR (y) (((hAx (z) (y) (x)).symm).symm)) ((hAx (x) (y) ((y ▷ x))).symm)).symm)
  have s9 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s10 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s12 : ∀ x y z w : α, (x ▷ (y ▷ z)) = (y ▷ (w ▷ z)) := fun x y z w => ((Eq.trans (((hLD (y) (w) (z)).symm).symm) ((s2 (x) ((y ▷ z)) ((y ▷ w))).symm)).symm)
  have s14 : ∀ x y z : α, (x ▷ y) = ((y ▷ z) ▷ (y ▷ y)) := fun x y z => (Eq.trans (((s3 (x) (y) (z)).symm).symm) (hLD (y) (z) (y)))
  have s19 : ∀ x y z : α, (x ▷ y) = (y ▷ (y ▷ (z ▷ y))) := fun x y z => ((Eq.trans (congrR (y) ((s3 (x) (y) (z)).symm)) ((s3 (x) (y) (x)).symm)).symm)
  have s21 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y)) := fun x y z => (Eq.trans (((s3 (x) (y) (x)).symm).symm) ((s12 (z) (y) (y) (x)).symm))
  have s24 : ∀ x y z : α, (x ▷ y) = ((z ▷ y) ▷ (z ▷ y)) := fun x y z => (Eq.trans (((s21 (x) (y) (z)).symm).symm) (hLD (z) (y) (y)))
  have s42 : ∀ x y z : α, (x ▷ y) = ((z ▷ y) ▷ (y ▷ y)) := fun x y z => ((Eq.trans (congrL ((y ▷ y)) (((hAx (z) (y) (x)).symm).symm)) ((s14 (x) (y) ((y ▷ x))).symm)).symm)
  have s71 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ (y ▷ y))) := fun x y z => ((Eq.trans (((s10 (z) (y) (y) (y)).symm).symm) (Eq.trans ((s24 (x) ((y ▷ y)) (z)).symm) ((s21 (x) (y) (x)).symm))).symm)
  have s95 : ∀ x y : α, (x ▷ y) = (y ▷ (y ▷ y)) := fun x y => (Eq.trans (((s42 (x) (y) (y)).symm).symm) ((hLD (y) (y) (y)).symm))
  have s117 : ∀ x y z : α, (x ▷ (y ▷ z)) = ((y ▷ (y ▷ y)) ▷ (x ▷ z)) := fun x y z => ((Eq.trans (congrL ((x ▷ z)) ((s95 (x) (y)).symm)) ((hLD (x) (y) (z)).symm)).symm)
  have s125 : ∀ x y : α, (x ▷ y) = (y ▷ (y ▷ (y ▷ y))) := fun x y => ((Eq.trans (congrR (y) ((s95 (x) (y)).symm)) ((s3 (x) (y) (x)).symm)).symm)
  have s134 : ∀ x y : α, (x ▷ (x ▷ x)) = (x ▷ (x ▷ (y ▷ x))) := fun x y => (Eq.trans ((s95 (x) (x)).symm) (s19 (x) (x) (y)))
  have s167 : ∀ x y : α, (x ▷ (x ▷ x)) = (y ▷ (x ▷ (x ▷ x))) := fun x y => (Eq.trans (((s134 (x) (x)).symm).symm) (Eq.trans (((s117 (x) (x) ((x ▷ x))).symm).symm) (Eq.trans (((s117 ((x ▷ (x ▷ x))) (x) ((x ▷ x))).symm).symm) (Eq.trans (congrR ((x ▷ (x ▷ x))) (congrR ((x ▷ (x ▷ x))) (((s125 (x) (x)).symm).symm))) ((s19 (y) ((x ▷ (x ▷ x))) (x)).symm)))))
  have s178 : ∀ x y z : α, (x ▷ y) = (z ▷ (z ▷ z)) := fun x y z => (Eq.trans (Eq.trans (Eq.trans (Eq.trans (((hAx (x) (y) (z)).symm).symm) (s71 (y) ((y ▷ z)) (x))) ((s167 ((y ▷ z)) (x)).symm)) ((s9 (y) (z) (z) (z)).symm)) ((s167 (z) (y)).symm))
  have s184 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((s178 (x) (y) (w)).symm).symm) ((hAx (z) (w) (w)).symm))
  exact fun x y z => (s184 (x) (x) (y) (z))

theorem atomic_337_40 : Implies Eq337 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (y ▷ z) := fun x y z => (Eq.trans (Eq.trans (Eq.trans (((hAx (x) (y) (z)).symm).symm) (Eq.trans (((hAx (y) ((z ▷ x)) (z)).symm).symm) (Eq.trans ((hLD (z) (x) (y)).symm) (hAx (z) ((x ▷ y)) (x))))) ((hAx (z) ((x ▷ y)) (x)).symm)) ((hAx (y) (z) (x)).symm))
  have s9 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (w)).symm).symm) (Eq.trans (((hAx (y) ((w ▷ x)) (w)).symm).symm) (Eq.trans ((hLD (w) (x) (y)).symm) ((s2 (z) (w) ((x ▷ y))).symm))))
  exact fun x y z => (s9 (x) (x) (y) (z))

theorem atomic_338_335 : Implies Eq338 Eq335 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_339_40 : Implies Eq339 Eq40 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = ((y ▷ z) ▷ (y ▷ z)) := fun x y z => (Eq.trans (((hAx (x) (y) (z)).symm).symm) (hLD (y) (z) (z)))
  have s6 : ∀ x y z : α, (x ▷ (y ▷ x)) = (z ▷ (x ▷ y)) := fun x y z => ((Eq.trans (((hAx (z) ((x ▷ y)) (x)).symm).symm) ((hLD (x) (y) (x)).symm)).symm)
  have s9 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s15 : ∀ x y z : α, (x ▷ y) = (z ▷ (y ▷ y)) := fun x y z => ((Eq.trans (((hAx (z) ((y ▷ y)) (y)).symm).symm) ((s4 (x) (y) (y)).symm)).symm)
  have s31 : ∀ x y z : α, (x ▷ y) = (y ▷ (z ▷ y)) := fun x y z => (Eq.trans (((s15 (x) (y) ((y ▷ z))).symm).symm) ((hLD (y) (z) (y)).symm))
  have s57 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ x))) = ((x ▷ y) ▷ (w ▷ (x ▷ z))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((s6 (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ x))).symm)).symm)
  have s66 : ∀ x y : α, (x ▷ y) = (y ▷ (y ▷ y)) := fun x y => ((Eq.trans (((s6 (y) (y) (x)).symm).symm) ((s15 (x) (y) (x)).symm)).symm)
  have s69 : ∀ x y : α, (x ▷ (y ▷ x)) = (x ▷ (y ▷ (y ▷ x))) := fun x y => (Eq.trans (Eq.trans (((s6 (x) (y) (x)).symm).symm) (s31 (x) ((x ▷ y)) (x))) ((s57 (x) (y) (y) (x)).symm))
  have s71 : ∀ x y z : α, (x ▷ y) = (z ▷ (z ▷ z)) := fun x y z => ((Eq.trans (((s69 (z) (z)).symm).symm) (Eq.trans (((s9 (z) (z) (z) (z)).symm).symm) (Eq.trans ((s66 (y) ((z ▷ z))).symm) ((hAx (x) (y) (z)).symm)))).symm)
  have s98 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((s71 (x) (y) (w)).symm).symm) ((hAx (z) (w) (w)).symm))
  exact fun x y z => (s98 (x) (x) (y) (z))

theorem atomic_340_40 : Implies Eq340 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (Eq.trans (Eq.trans (hAx (x) (x) (x) (x)) (hLD (x) (x) (x))) ((hAx (z) ((x ▷ x)) (x) (x)).symm)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_341_40 : Implies Eq341 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  have s11 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (z)).symm).symm) ((s2 (z) (w) ((x ▷ x))).symm))
  exact fun x y z => (s11 (x) (x) (y) (z))

theorem atomic_342_335 : Implies Eq342 Eq335 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (Eq.trans (Eq.trans (((hAx (x) (y) ((x ▷ z))).symm).symm) (Eq.trans ((hLD (x) (z) (y)).symm) (hAx (x) ((z ▷ y)) (x)))) ((hAx (x) ((z ▷ y)) (x)).symm)) ((hAx (z) (y) (x)).symm))
  exact fun x y => (Eq.trans (s2 (x) (y) (y)) (((hAx (y) (y) (y)).symm).symm))

theorem atomic_343_40 : Implies Eq343 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  have s14 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (z)).symm).symm) ((s2 (z) (w) ((x ▷ z))).symm))
  exact fun x y z => (s14 (x) (x) (y) (z))

theorem atomic_344_40 : Implies Eq344 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (x) ((y ▷ z)) (x) (x)).symm)) ((hAx (y) (z) (x) (z)).symm))

theorem atomic_345_40 : Implies Eq345 Eq40 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (Eq.trans (Eq.trans (((hAx (x) (y) ((y ▷ z))).symm).symm) (Eq.trans ((hLD (y) (z) (x)).symm) (hAx (y) ((z ▷ x)) (x)))) ((hAx (y) ((z ▷ x)) (x)).symm)) ((hAx (x) (z) (y)).symm))
  have s5 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (z)).symm).symm) ((s3 (z) (w) ((y ▷ x))).symm))
  exact fun x y z => (s5 (x) (x) (y) (z))

theorem atomic_346_335 : Implies Eq346 Eq335 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_347_40 : Implies Eq347 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (y) (x)).symm))
  have s3 : ∀ x y z w : α, (x ▷ y) = ((z ▷ y) ▷ (w ▷ z)) := fun x y z w => ((Eq.trans (congrR ((z ▷ y)) (((hAx (w) (z) (y)).symm).symm)) ((hAx (x) (y) ((z ▷ y))).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ y) = ((z ▷ y) ▷ (z ▷ z)) := fun x y z => (Eq.trans (((hAx (x) (y) (z)).symm).symm) (hLD (z) (y) (z)))
  have s19 : ∀ x y z w u : α, (x ▷ y) = (z ▷ (w ▷ u)) := fun x y z w u => (Eq.trans (((s3 (x) (y) (u) (w)).symm).symm) ((s2 (z) ((w ▷ u)) ((u ▷ y))).symm))
  have s64 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((s7 (x) (y) (x)).symm).symm) ((s19 (z) (w) ((x ▷ y)) (x) (x)).symm))
  exact fun x y z => (s64 (x) (x) (y) (z))

theorem atomic_348_40 : Implies Eq348 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (Eq.trans (Eq.trans (Eq.trans (Eq.trans (hAx (x) (x) ((x ▷ y)) (x)) ((hLD (x) (y) (x)).symm)) ((hAx (x) (y) (x) (x)).symm)) (hAx (x) (y) ((y ▷ z)) (x))) ((hLD (y) (z) (x)).symm)) ((hAx (y) (z) (y) (x)).symm))

theorem atomic_349_40 : Implies Eq349 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  have s10 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (z)).symm).symm) ((s2 (z) (w) ((z ▷ x))).symm))
  exact fun x y z => (s10 (x) (x) (y) (z))

theorem atomic_350_335 : Implies Eq350 Eq335 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_351_40 : Implies Eq351 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (w) (x)).symm))
  exact fun x y z => (s2 (x) (x) (y) (z))

theorem atomic_352_40 : Implies Eq352 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_353_40 : Implies Eq353 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (x) ((x ▷ y)) (x) (x)).symm)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_354_335 : Implies Eq354 Eq335 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y) (y))

theorem atomic_355_40 : Implies Eq355 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_356_40 : Implies Eq356 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_357_40 : Implies Eq357 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (x) (x) (x)) ((hAx (y) (z) (x) (x) (x)).symm))

theorem atomic_358_0 : Implies Eq358 Eq0 := by
  intro α _ hLD hAx
  exact fun x => rfl

theorem atomic_359_307 : Implies Eq359 Eq307 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ x) = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (((hLD (x) (x) (y)).symm).symm) ((hAx (x) ((x ▷ y))).symm)).symm)
  exact fun x y => (s4 (x) (y))

theorem atomic_359_358 : Implies Eq359 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_360_358 : Implies Eq360 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_361_306 : Implies Eq361 Eq306 := by
  intro α _ hLD hAx
  have s6 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) ((x ▷ x)) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x => (s6 (x))

theorem atomic_361_358 : Implies Eq361 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_362_310 : Implies Eq362 Eq310 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ x) = (x ▷ (y ▷ z)) := fun x y z => ((Eq.trans (((hLD (x) (y) (z)).symm).symm) ((hAx (x) (y) ((x ▷ z))).symm)).symm)
  exact fun x y z => (s3 (x) (y) (z))

theorem atomic_362_359 : Implies Eq362 Eq359 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_362_360 : Implies Eq362 Eq360 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_362_361 : Implies Eq362 Eq361 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_363_358 : Implies Eq363 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_364_312 : Implies Eq364 Eq312 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = ((y ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((hAx (y) (x)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s7 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((hAx (x) (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s8 : ∀ x y z : α, ((x ▷ x) ▷ ((y ▷ x) ▷ z)) = ((y ▷ x) ▷ (y ▷ z)) := fun x y z => (Eq.trans (congrL (((y ▷ x) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD ((y ▷ x)) (y) (z)).symm))
  have s15 : ∀ x y : α, (x ▷ x) = (y ▷ (x ▷ y)) := fun x y => ((Eq.trans (((s7 (y) (x)).symm).symm) (Eq.trans ((s8 (x) (y) (y)).symm) (Eq.trans (congrR ((x ▷ x)) ((hAx (x) (y)).symm)) ((s2 (x) (x)).symm)))).symm)
  exact fun x y => (s15 (x) (y))

theorem atomic_364_358 : Implies Eq364 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_365_362 : Implies Eq365 Eq362 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (y) (x)).symm)))
  exact fun x y z => (Eq.trans (s2 (x) (y)) (((hAx (y) (x) (z)).symm).symm))

theorem atomic_365_369 : Implies Eq365 Eq369 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (y) (x)).symm)))
  exact fun x y z => (Eq.trans (s2 (x) (z)) (((hAx (z) (y) (x)).symm).symm))

theorem atomic_365_370 : Implies Eq365 Eq370 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (y) (x)).symm)))
  exact fun x y z => (Eq.trans (s2 (x) (z)) (((hAx (z) (y) (y)).symm).symm))

theorem atomic_365_371 : Implies Eq365 Eq371 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (y) (x)).symm)))
  exact fun x y z => (Eq.trans (s2 (x) (z)) (((hAx (z) (y) (z)).symm).symm))

theorem atomic_365_372 : Implies Eq365 Eq372 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx (y) (x) (x)).symm)) ((hAx (y) (y) (x)).symm)))
  exact fun x y z w => (Eq.trans (s2 (x) (z)) (((hAx (z) (y) (w)).symm).symm))

theorem atomic_366_358 : Implies Eq366 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomicFin_367_313 : FinImplies Eq367 Eq313 := by
  intro n _ hLD hAx
  exact SelfDistributive.FiniteZeropotent.jezek_finite_e367_implies_e313 hLD hAx

theorem atomic_367_359 : Implies Eq367 Eq359 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  have s5 : ∀ x y z : α, (x ▷ x) = ((y ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrL (z) ((s4 (z) (y)).symm)) ((hAx (x) (z)).symm)).symm)
  exact fun x y => (s5 (x) (x) (y))

theorem atomic_367_366 : Implies Eq367 Eq366 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  have s5 : ∀ x y z : α, (x ▷ x) = ((y ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrL (z) ((s4 (z) (y)).symm)) ((hAx (x) (z)).symm)).symm)
  exact fun x y => (s5 (x) (y) (x))

theorem atomic_367_368 : Implies Eq367 Eq368 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ x) = (y ▷ y) := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  have s5 : ∀ x y z : α, (x ▷ x) = ((y ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrL (z) ((s4 (z) (y)).symm)) ((hAx (x) (z)).symm)).symm)
  exact fun x y z => (s5 (x) (y) (z))

theorem atomic_368_367 : Implies Eq368 Eq367 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_369_360 : Implies Eq369 Eq360 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_369_363 : Implies Eq369 Eq363 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_369_366 : Implies Eq369 Eq366 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_370_360 : Implies Eq370 Eq360 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_370_364 : Implies Eq370 Eq364 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_370_367 : Implies Eq370 Eq367 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_371_361 : Implies Eq371 Eq361 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_371_363 : Implies Eq371 Eq363 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_371_367 : Implies Eq371 Eq367 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_372_365 : Implies Eq372 Eq365 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (y) (x) (z))

theorem atomic_373_37 : Implies Eq373 Eq37 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (x) (z)).symm))
  exact fun x y => (s4 (x) (x) (y))

theorem atomic_374_358 : Implies Eq374 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_375_37 : Implies Eq375 Eq37 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  exact fun x y => (s3 (x) (x) (y))

theorem atomic_376_324 : Implies Eq376 Eq324 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (congrL ((x ▷ y)) (((hAx (x) (y)).symm).symm)) ((hAx ((x ▷ y)) (x)).symm)) ((hAx (x) (y)).symm)).symm)
  have s3 : ∀ x y z : α, (x ▷ (y ▷ z)) = (((x ▷ y) ▷ (x ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) ((hLD (x) (y) (z)).symm)) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s11 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (((s3 (x) (y) (y)).symm).symm) (Eq.trans (congrL (x) ((s2 (x) (y)).symm)) ((hAx (x) (y)).symm))).symm)
  have s14 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ x)) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (((s11 ((x ▷ y)) (x)).symm).symm) ((hLD (x) (y) (x)).symm)))
  exact fun x y => (s14 (x) (y))

theorem atomic_377_358 : Implies Eq377 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_378_326 : Implies Eq378 Eq326 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ (y ▷ z)) := fun x y z => (Eq.trans (Eq.trans (((hAx (x) (y) ((x ▷ z))).symm).symm) (Eq.trans ((hLD (x) (y) (z)).symm) (hAx (x) ((y ▷ z)) (x)))) ((hAx (x) ((y ▷ z)) (x)).symm))
  exact fun x y z => (s2 (x) (y) (z))

theorem atomic_378_359 : Implies Eq378 Eq359 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_378_377 : Implies Eq378 Eq377 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_379_37 : Implies Eq379 Eq37 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  exact fun x y => (s3 (x) (x) (y))

theorem atomic_380_360 : Implies Eq380 Eq360 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_380_374 : Implies Eq380 Eq374 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_380_377 : Implies Eq380 Eq377 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_381_37 : Implies Eq381 Eq37 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (x) (z) (x)).symm))
  exact fun x y => (s2 (x) (x) (y))

theorem atomic_382_37 : Implies Eq382 Eq37 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (x) (y) (x) (x)).symm))

theorem atomic_383_325 : Implies Eq383 Eq325 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hAx (x) (y)).symm).symm)) ((hAx (x) ((y ▷ x))).symm)).symm)
  have s6 : ∀ x y z : α, ((x ▷ y) ▷ (z ▷ y)) = (((x ▷ y) ▷ z) ▷ (y ▷ x)) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hAx (y) (x)).symm).symm)) ((hLD ((x ▷ y)) (z) (y)).symm)).symm)
  have s8 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s11 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (((s6 (x) (y) (x)).symm).symm) (Eq.trans (congrL ((y ▷ x)) ((s2 (x) (y)).symm)) ((hAx ((y ▷ x)) (x)).symm))) ((hAx (x) (y)).symm)).symm)
  have s12 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((s2 (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s28 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (Eq.trans (Eq.trans (Eq.trans ((congrR (x) ((s12 (y)).symm)).symm) (Eq.trans (((s8 (x) (y) (y) (y)).symm).symm) (Eq.trans ((s12 ((x ▷ y))).symm) (hLD ((x ▷ y)) (x) (y))))) (congrR (((x ▷ y) ▷ x)) ((hAx (y) (x)).symm))) ((s6 (x) (y) (x)).symm)) ((s11 (x) (y)).symm)).symm)
  exact fun x y => (s28 (x) (y))

theorem atomic_383_374 : Implies Eq383 Eq374 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hAx (x) (y)).symm).symm)) ((hAx (x) ((y ▷ x))).symm)).symm)
  have s6 : ∀ x y z : α, ((x ▷ y) ▷ (z ▷ y)) = (((x ▷ y) ▷ z) ▷ (y ▷ x)) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hAx (y) (x)).symm).symm)) ((hLD ((x ▷ y)) (z) (y)).symm)).symm)
  have s8 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s11 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (((s6 (x) (y) (x)).symm).symm) (Eq.trans (congrL ((y ▷ x)) ((s2 (x) (y)).symm)) ((hAx ((y ▷ x)) (x)).symm))) ((hAx (x) (y)).symm)).symm)
  have s12 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((s2 (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s28 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (Eq.trans (Eq.trans (Eq.trans ((congrR (x) ((s12 (y)).symm)).symm) (Eq.trans (((s8 (x) (y) (y) (y)).symm).symm) (Eq.trans ((s12 ((x ▷ y))).symm) (hLD ((x ▷ y)) (x) (y))))) (congrR (((x ▷ y) ▷ x)) ((hAx (y) (x)).symm))) ((s6 (x) (y) (x)).symm)) ((s11 (x) (y)).symm)).symm)
  have s31 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans ((congrL (x) ((s28 (y) (x)).symm)).symm) (Eq.trans (((s28 ((y ▷ (x ▷ x))) (x)).symm).symm) ((hAx ((x ▷ x)) (y)).symm))))
  exact fun x y => (s31 (x) (y))

theorem atomic_384_358 : Implies Eq384 Eq358 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_385_40 : Implies Eq385 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ (x ▷ y)) := fun x y z => ((Eq.trans (((hAx (z) ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx (y) (x) (z)).symm)) ((hAx (x) (y) (x)).symm))).symm)
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (Eq.trans (Eq.trans (((hAx (x) (y) (((y ▷ z) ▷ (y ▷ w)))).symm).symm) (Eq.trans (congrR ((y ▷ x)) ((hLD (y) (z) (w)).symm)) ((hLD (y) (x) ((z ▷ w))).symm))) ((s2 (x) ((z ▷ w)) (y)).symm)) ((s2 (z) (w) (x)).symm))
  exact fun x y z => (s6 (x) (x) (y) (z))

theorem atomic_386_331 : Implies Eq386 Eq331 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans ((congrL (x) ((hAx (y) (y)).symm)).symm) (Eq.trans (congrL (x) (((hAx ((y ▷ y)) (y)).symm).symm)) ((hAx (x) ((y ▷ y))).symm))))
  have s9 : ∀ x y : α, (x ▷ y) = (y ▷ x) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (((hAx ((y ▷ y)) (x)).symm).symm) (Eq.trans ((s2 ((x ▷ x)) (y)).symm) ((hAx (y) (x)).symm))))
  exact fun x y => (Eq.trans (s9 (x) (y)) (((s2 (y) (x)).symm).symm))

theorem atomic_387_38 : Implies Eq387 Eq38 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y)).symm).symm) ((hAx (z) (y)).symm))
  exact fun x y => (s3 (x) (x) (y))

theorem atomic_388_40 : Implies Eq388 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (y) (x)).symm))
  have s9 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (w)).symm).symm) ((s2 (z) (w) ((y ▷ y))).symm))
  exact fun x y z => (s9 (x) (x) (y) (z))

theorem atomic_389_40 : Implies Eq389 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ x) = (x ▷ (y ▷ z)) := fun x y z => (Eq.trans (Eq.trans (((hAx (x) (x) (z)).symm).symm) (Eq.trans (((hAx ((x ▷ z)) (x) (y)).symm).symm) (Eq.trans ((hLD (x) (y) (z)).symm) (hAx (x) ((y ▷ z)) (x))))) ((hAx (x) ((y ▷ z)) (x)).symm))
  have s3 : ∀ x y : α, (x ▷ x) = (x ▷ y) := fun x y => (Eq.trans (Eq.trans (((hAx (x) (x) (x)).symm).symm) (Eq.trans (((hAx ((x ▷ x)) (x) (x)).symm).symm) (Eq.trans (((hAx ((x ▷ x)) ((x ▷ x)) (x)).symm).symm) (Eq.trans (((hAx (((x ▷ x) ▷ x)) ((x ▷ x)) (y)).symm).symm) (Eq.trans ((hLD ((x ▷ x)) (y) (x)).symm) ((hAx ((y ▷ x)) (x) (x)).symm)))))) ((hAx (x) (y) (x)).symm))
  have s4 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => (Eq.trans (Eq.trans (Eq.trans (((s2 (x) (y) (x)).symm).symm) (Eq.trans (((hAx (x) ((y ▷ x)) (x)).symm).symm) (Eq.trans (((hAx (((y ▷ x) ▷ x)) (x) (y)).symm).symm) (Eq.trans (congrL (((y ▷ x) ▷ x)) (((hAx (x) (y) (x)).symm).symm)) ((hLD ((y ▷ x)) (x) (x)).symm))))) ((hAx ((x ▷ x)) (y) (x)).symm)) ((hAx (y) (x) (x)).symm))
  have s5 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans ((s3 (x) (y)).symm) (s3 (x) (z)))
  have s9 : ∀ x y z : α, (x ▷ x) = (y ▷ z) := fun x y z => (Eq.trans (((s4 (x) (y)).symm).symm) (s5 (y) (x) (z)))
  exact fun x y z => (s9 (x) (y) (z))

theorem atomic_390_38 : Implies Eq390 Eq38 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (y) (x)).symm))
  exact fun x y => (s2 (x) (x) (y))

theorem atomic_391_40 : Implies Eq391 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (y) (x)).symm))
  have s10 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (w)).symm).symm) ((s2 (z) (w) ((y ▷ w))).symm))
  exact fun x y z => (s10 (x) (x) (y) (z))

theorem atomic_392_40 : Implies Eq392 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (Eq.trans (hAx (x) (x) (x) (z)) (hAx ((x ▷ x)) (z) (x) (x))) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_393_40 : Implies Eq393 Eq40 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e393_implies_e40 hLD hAx

theorem atomic_394_363 : Implies Eq394 Eq363 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_394_374 : Implies Eq394 Eq374 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_394_384 : Implies Eq394 Eq384 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_395_40 : Implies Eq395 Eq40 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e395_implies_e40 hLD hAx

theorem atomic_396_40 : Implies Eq396 Eq40 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e396_implies_e40 hLD hAx

theorem atomic_397_40 : Implies Eq397 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans (((hAx (x) (y) (z)).symm).symm) (Eq.trans (congrL (x) (((hAx (z) (y) (x)).symm).symm)) ((hAx (x) (z) ((x ▷ y))).symm)))
  have s5 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (z)).symm).symm) (Eq.trans (((hAx ((z ▷ y)) (x) (z)).symm).symm) (Eq.trans ((hLD (z) (x) (y)).symm) ((s2 (z) (w) ((x ▷ y))).symm))))
  exact fun x y z => (s5 (x) (x) (y) (z))

theorem atomic_398_38 : Implies Eq398 Eq38 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (y) (x)).symm))
  exact fun x y => (s3 (x) (x) (y))

theorem atomic_399_40 : Implies Eq399 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (y) (x)).symm))
  have s9 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (w)).symm).symm) ((s2 (z) (w) ((w ▷ y))).symm))
  exact fun x y z => (s9 (x) (x) (y) (z))

theorem atomic_400_40 : Implies Eq400 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (Eq.trans (hAx (x) (x) (x) (x)) ((hAx ((y ▷ z)) (x) (x) (x)).symm)) ((hAx (y) (z) (y) (x)).symm))

theorem atomic_401_40 : Implies Eq401 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (Eq.trans (Eq.trans (hAx (x) (x) (x)) (hAx ((x ▷ x)) (x) (x))) ((hAx ((x ▷ x)) (y) (x)).symm)) ((hAx (y) (z) (x)).symm))

theorem atomic_402_38 : Implies Eq402 Eq38 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (y) (x)).symm))
  exact fun x y => (s2 (x) (x) (y))

theorem atomic_403_40 : Implies Eq403 Eq40 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans (((hAx (x) (y) (x)).symm).symm) ((hAx (z) (w) (x)).symm))
  exact fun x y z => (s2 (x) (x) (y) (z))

theorem atomic_404_40 : Implies Eq404 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_405_40 : Implies Eq405 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (Eq.trans (Eq.trans (hAx (x) (x) (x) (x)) (hAx ((x ▷ x)) (x) (x) (x))) ((hAx ((x ▷ x)) (y) (x) (x)).symm)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_406_38 : Implies Eq406 Eq38 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (y) (x) (x) (x)).symm))

theorem atomic_407_40 : Implies Eq407 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_408_40 : Implies Eq408 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (x) (x)) ((hAx (y) (z) (x) (x)).symm))

theorem atomic_409_40 : Implies Eq409 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (x) (x) (x)) ((hAx (y) (z) (x) (x) (x)).symm))

end

end SelfDistributive.AtomicEdges
