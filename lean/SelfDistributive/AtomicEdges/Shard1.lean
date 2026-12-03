module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.HardEdges
public import SelfDistributive.FiniteZeropotent

/-! # Atomic Chiral LD Implication Proofs — Shard 1 (214 theorems) -/

namespace SelfDistributive.AtomicEdges

open SelfDistributive SelfDistributive.Equations

@[expose] public section

theorem atomic_8_49 : Implies Eq8 Eq49 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ y)))

theorem atomic_8_50 : Implies Eq8 Eq50 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_8_99 : Implies Eq8 Eq99 := by
  intro α _ hLD hAx
  have s5 : ∀ x y z : α, x = (x ▷ ((x ▷ y) ▷ z)) := fun x y z => (Eq.trans (((hAx (x) (z)).symm).symm) (Eq.trans (congrL ((x ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (x) ((x ▷ y)) (z)).symm)))
  exact fun x y => (s5 (x) (x) (y))

theorem atomic_8_100 : Implies Eq8 Eq100 := by
  intro α _ hLD hAx
  have s5 : ∀ x y z : α, x = (x ▷ ((x ▷ y) ▷ z)) := fun x y z => (Eq.trans (((hAx (x) (z)).symm).symm) (Eq.trans (congrL ((x ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (x) ((x ▷ y)) (z)).symm)))
  exact fun x y => (s5 (x) (y) (x))

theorem atomic_8_101 : Implies Eq8 Eq101 := by
  intro α _ hLD hAx
  have s5 : ∀ x y z : α, x = (x ▷ ((x ▷ y) ▷ z)) := fun x y z => (Eq.trans (((hAx (x) (z)).symm).symm) (Eq.trans (congrL ((x ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (x) ((x ▷ y)) (z)).symm)))
  exact fun x y => (s5 (x) (y) (y))

theorem atomic_8_102 : Implies Eq8 Eq102 := by
  intro α _ hLD hAx
  have s5 : ∀ x y z : α, x = (x ▷ ((x ▷ y) ▷ z)) := fun x y z => (Eq.trans (((hAx (x) (z)).symm).symm) (Eq.trans (congrL ((x ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (x) ((x ▷ y)) (z)).symm)))
  exact fun x y z => (s5 (x) (y) (z))

theorem atomic_8_151 : Implies Eq8 Eq151 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrR (x) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  exact fun x y => ((Eq.trans (congrL ((x ▷ y)) ((s2 (x)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_8_204 : Implies Eq8 Eq204 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrR (x) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  exact fun x y => ((Eq.trans (congrL (x) ((hAx (x) (y)).symm)) ((s2 (x)).symm)).symm)

theorem atomic_8_326 : Implies Eq8 Eq326 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrR (x) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s4 : ∀ x y z : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ (y ▷ z))) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hLD (x) (y) (z)).symm).symm)) ((hAx ((x ▷ y)) ((x ▷ z))).symm)).symm)
  have s5 : ∀ x y z : α, x = (x ▷ ((x ▷ y) ▷ z)) := fun x y z => (Eq.trans (((hAx (x) (z)).symm).symm) (Eq.trans (congrL ((x ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (x) ((x ▷ y)) (z)).symm)))
  have s6 : ∀ x y z : α, (x ▷ (y ▷ (x ▷ z))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) (y) ((x ▷ z))).symm)).symm)
  have s7 : ∀ x y : α, (x ▷ y) = (((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ y)) := fun x y => ((Eq.trans ((hLD ((x ▷ y)) (x) (y)).symm) ((s2 ((x ▷ y))).symm)).symm)
  have s8 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s2 (x)).symm).symm)) ((hLD (x) (y) (x)).symm)).symm)
  have s10 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s15 : ∀ x y : α, ((x ▷ y) ▷ x) = (((x ▷ y) ▷ x) ▷ (x ▷ y)) := fun x y => (Eq.trans (congrR ((x ▷ y)) (((hAx (x) (y)).symm).symm)) (s8 ((x ▷ y)) (x)))
  have s16 : ∀ x y z : α, (x ▷ ((y ▷ z) ▷ y)) = ((x ▷ y) ▷ (x ▷ (z ▷ y))) := fun x y z => (Eq.trans (congrR (x) ((s8 (y) (z)).symm)) (hLD (x) (y) ((z ▷ y))))
  have s19 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ y))) = ((x ▷ (y ▷ z)) ▷ (x ▷ y)) := fun x y z => (Eq.trans (congrR (x) (((s8 (y) (z)).symm).symm)) (hLD (x) ((y ▷ z)) (y)))
  have s23 : ∀ x y z : α, (x ▷ ((y ▷ z) ▷ y)) = (((x ▷ y) ▷ (x ▷ z)) ▷ (x ▷ y)) := fun x y z => (Eq.trans (((s16 (x) (y) (z)).symm).symm) (Eq.trans (congrR ((x ▷ y)) (((hLD (x) (z) (y)).symm).symm)) (s8 ((x ▷ y)) ((x ▷ z)))))
  have s29 : ∀ x y : α, (x ▷ ((y ▷ x) ▷ y)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (Eq.trans ((s6 (x) (y) (y)).symm) (Eq.trans (((s19 (x) (y) (x)).symm).symm) (Eq.trans (congrL ((x ▷ y)) (((s8 (x) (y)).symm).symm)) ((s8 ((x ▷ y)) (x)).symm)))) ((s16 (x) (y) (x)).symm)).symm)
  have s34 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ y))) = (x ▷ ((y ▷ z) ▷ y)) := fun x y z => (Eq.trans (Eq.trans (Eq.trans (((s19 (x) (y) (z)).symm).symm) (Eq.trans (congrR ((x ▷ (y ▷ z))) (((s4 (x) (y) (z)).symm).symm)) (s8 ((x ▷ (y ▷ z))) ((x ▷ y))))) ((s23 (x) ((y ▷ z)) (y)).symm)) (congrR (x) ((s15 (y) (z)).symm)))
  have s47 : ∀ x y z : α, ((x ▷ y) ▷ (x ▷ z)) = (((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ z)) := fun x y z => ((Eq.trans ((congrL (((x ▷ y) ▷ z)) (s29 (x) (y))).symm) (Eq.trans (congrL (((x ▷ y) ▷ z)) (((s29 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) (x) (z)).symm))).symm)
  have s50 : ∀ x y z : α, ((x ▷ y) ▷ x) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans (((s47 (x) (y) (z)).symm).symm) (Eq.trans (congrR (((x ▷ y) ▷ x)) (congrL (z) (((s7 (x) (y)).symm).symm))) ((s5 (((x ▷ y) ▷ x)) (((x ▷ y) ▷ y)) (z)).symm))).symm)
  have s66 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ (w ▷ z)))) = ((x ▷ y) ▷ x) := fun x y z w => ((Eq.trans (((s50 (x) (y) (((z ▷ w) ▷ z))).symm).symm) (Eq.trans (congrR ((x ▷ y)) ((s34 (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ (w ▷ z)))).symm))).symm)
  have s71 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((s66 (x) (y) (y) (x)).symm) (Eq.trans (congrR (x) (congrR (y) (((s8 (y) (x)).symm).symm))) (s34 (x) (y) ((y ▷ x))))) (congrR (x) (congrL (y) ((hAx (y) (x)).symm)))) (congrR (x) ((s2 (y)).symm))).symm)
  have s73 : ∀ x y z : α, (x ▷ y) = (x ▷ (y ▷ z)) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans (Eq.trans ((congrR (x) ((s2 ((y ▷ z))).symm)).symm) (Eq.trans (congrR (x) (congrL ((y ▷ z)) (((s4 (y) (z) (x)).symm).symm))) ((s34 (x) ((y ▷ z)) ((y ▷ (z ▷ x)))).symm))) (congrR (x) ((s10 (y) (z) ((z ▷ x)) (z)).symm))) (s66 (x) (y) (z) ((z ▷ x)))) ((s71 (x) (y)).symm)).symm)
  exact fun x y z => (s73 (x) (y) (z))

theorem atomic_9_100 : Implies Eq9 Eq100 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((x ▷ y)))

theorem atomic_9_103 : Implies Eq9 Eq103 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ x)))

theorem atomic_9_106 : Implies Eq9 Eq106 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ y)))

theorem atomic_9_109 : Implies Eq9 Eq109 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_9_152 : Implies Eq9 Eq152 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((hAx (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((hLD (x) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ (x ▷ y)) = (x ▷ ((z ▷ x) ▷ y)) := fun x y z => (Eq.trans (congrL ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) ((z ▷ x)) (y)).symm))
  have s7 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ x))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)).symm)
  have s10 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s11 : ∀ x y z w : α, ((x ▷ y) ▷ (z ▷ (x ▷ w))) = (((x ▷ y) ▷ z) ▷ (x ▷ (y ▷ w))) := fun x y z w => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hLD (x) (y) (w)).symm).symm)) ((hLD ((x ▷ y)) (z) ((x ▷ w))).symm)).symm)
  have s13 : ∀ x y z : α, ((x ▷ y) ▷ (y ▷ z)) = ((x ▷ y) ▷ ((x ▷ y) ▷ z)) := fun x y z => ((Eq.trans (congrL (((x ▷ y) ▷ z)) (((s2 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) (y) (z)).symm)).symm)
  have s20 : ∀ x y : α, (x ▷ y) = (x ▷ ((x ▷ y) ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrL (((x ▷ y) ▷ (x ▷ y))) (((s3 (x) (y)).symm).symm)) ((s3 ((x ▷ y)) ((x ▷ x))).symm)).symm)
  have s22 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ (y ▷ y))) := fun x y => (Eq.trans (Eq.trans (((s20 (x) (y)).symm).symm) (hLD (x) ((x ▷ y)) ((x ▷ y)))) ((s10 (x) (x) (y) (y)).symm))
  have s24 : ∀ x y z : α, (x ▷ (y ▷ ((x ▷ z) ▷ (x ▷ z)))) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((s20 (x) (z)).symm).symm)) ((hLD (x) (y) (((x ▷ z) ▷ (x ▷ z)))).symm)).symm)
  have s26 : ∀ x y z : α, (x ▷ (y ▷ z)) = ((x ▷ (x ▷ y)) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((s24 (x) ((x ▷ y)) (z)).symm) (Eq.trans ((congrR (x) ((s11 (x) (y) ((x ▷ z)) (z)).symm)).symm) (Eq.trans (congrR (x) (congrL ((x ▷ (y ▷ z))) ((hLD (x) (y) (z)).symm))) ((s20 (x) ((y ▷ z))).symm)))).symm)
  have s28 : ∀ x y : α, x = ((x ▷ y) ▷ (y ▷ x)) := fun x y => ((Eq.trans (Eq.trans (((s13 (x) (y) (x)).symm).symm) (Eq.trans (((s6 ((x ▷ y)) (x) (x)).symm).symm) (Eq.trans ((congrR ((x ▷ y)) (s7 (x) ((x ▷ y)) (x))).symm) (Eq.trans (congrR ((x ▷ y)) (congrL (((x ▷ y) ▷ (x ▷ x))) (((s3 (x) (y)).symm).symm))) ((s20 ((x ▷ y)) ((x ▷ x))).symm))))) ((s3 (x) (y)).symm)).symm)
  have s32 : ∀ x y z : α, (x ▷ (y ▷ z)) = (x ▷ ((y ▷ y) ▷ z)) := fun x y z => ((Eq.trans (((s26 (x) ((y ▷ y)) (z)).symm).symm) (Eq.trans (congrL ((x ▷ z)) ((s22 (x) (y)).symm)) ((hLD (x) (y) (z)).symm))).symm)
  have s39 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (congrR (x) (congrR (x) (((s3 (y) (y)).symm).symm))) ((s22 (x) ((y ▷ y))).symm))
  have s56 : ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ (y ▷ x)) := fun x y => ((Eq.trans (((s32 ((x ▷ (x ▷ y))) (y) (x)).symm).symm) (Eq.trans (congrL (((y ▷ y) ▷ x)) (((s39 (x) (y)).symm).symm)) ((s28 (x) ((y ▷ y))).symm))).symm)
  have s59 : ∀ x y : α, x = ((x ▷ x) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ x)) ((s2 (y) (x)).symm)).symm) (Eq.trans (congrL (((y ▷ x) ▷ x)) (congrR (x) (((hAx (x) (y)).symm).symm))) ((s56 (x) ((y ▷ x))).symm))).symm)
  exact fun x y => (s59 (x) (y))

theorem atomic_9_155 : Implies Eq9 Eq155 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((hLD (x) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_9_158 : Implies Eq9 Eq158 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((hAx (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((hLD (x) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ (x ▷ y)) = (x ▷ ((z ▷ x) ▷ y)) := fun x y z => (Eq.trans (congrL ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) ((z ▷ x)) (y)).symm))
  have s7 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ x))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)).symm)
  have s13 : ∀ x y z : α, ((x ▷ y) ▷ (y ▷ z)) = ((x ▷ y) ▷ ((x ▷ y) ▷ z)) := fun x y z => ((Eq.trans (congrL (((x ▷ y) ▷ z)) (((s2 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) (y) (z)).symm)).symm)
  have s20 : ∀ x y : α, (x ▷ y) = (x ▷ ((x ▷ y) ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrL (((x ▷ y) ▷ (x ▷ y))) (((s3 (x) (y)).symm).symm)) ((s3 ((x ▷ y)) ((x ▷ x))).symm)).symm)
  have s28 : ∀ x y : α, x = ((x ▷ y) ▷ (y ▷ x)) := fun x y => ((Eq.trans (Eq.trans (((s13 (x) (y) (x)).symm).symm) (Eq.trans (((s6 ((x ▷ y)) (x) (x)).symm).symm) (Eq.trans ((congrR ((x ▷ y)) (s7 (x) ((x ▷ y)) (x))).symm) (Eq.trans (congrR ((x ▷ y)) (congrL (((x ▷ y) ▷ (x ▷ x))) (((s3 (x) (y)).symm).symm))) ((s20 ((x ▷ y)) ((x ▷ x))).symm))))) ((s3 (x) (y)).symm)).symm)
  exact fun x y => (s28 (x) (y))

theorem atomic_9_360 : Implies Eq9 Eq360 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((hAx (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((hLD (x) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ (x ▷ y)) = (x ▷ ((z ▷ x) ▷ y)) := fun x y z => (Eq.trans (congrL ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) ((z ▷ x)) (y)).symm))
  have s7 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ x))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)).symm)
  have s10 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s11 : ∀ x y z w : α, ((x ▷ y) ▷ (z ▷ (x ▷ w))) = (((x ▷ y) ▷ z) ▷ (x ▷ (y ▷ w))) := fun x y z w => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hLD (x) (y) (w)).symm).symm)) ((hLD ((x ▷ y)) (z) ((x ▷ w))).symm)).symm)
  have s13 : ∀ x y z : α, ((x ▷ y) ▷ (y ▷ z)) = ((x ▷ y) ▷ ((x ▷ y) ▷ z)) := fun x y z => ((Eq.trans (congrL (((x ▷ y) ▷ z)) (((s2 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) (y) (z)).symm)).symm)
  have s20 : ∀ x y : α, (x ▷ y) = (x ▷ ((x ▷ y) ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrL (((x ▷ y) ▷ (x ▷ y))) (((s3 (x) (y)).symm).symm)) ((s3 ((x ▷ y)) ((x ▷ x))).symm)).symm)
  have s22 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ (y ▷ y))) := fun x y => (Eq.trans (Eq.trans (((s20 (x) (y)).symm).symm) (hLD (x) ((x ▷ y)) ((x ▷ y)))) ((s10 (x) (x) (y) (y)).symm))
  have s24 : ∀ x y z : α, (x ▷ (y ▷ ((x ▷ z) ▷ (x ▷ z)))) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((s20 (x) (z)).symm).symm)) ((hLD (x) (y) (((x ▷ z) ▷ (x ▷ z)))).symm)).symm)
  have s26 : ∀ x y z : α, (x ▷ (y ▷ z)) = ((x ▷ (x ▷ y)) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((s24 (x) ((x ▷ y)) (z)).symm) (Eq.trans ((congrR (x) ((s11 (x) (y) ((x ▷ z)) (z)).symm)).symm) (Eq.trans (congrR (x) (congrL ((x ▷ (y ▷ z))) ((hLD (x) (y) (z)).symm))) ((s20 (x) ((y ▷ z))).symm)))).symm)
  have s28 : ∀ x y : α, x = ((x ▷ y) ▷ (y ▷ x)) := fun x y => ((Eq.trans (Eq.trans (((s13 (x) (y) (x)).symm).symm) (Eq.trans (((s6 ((x ▷ y)) (x) (x)).symm).symm) (Eq.trans ((congrR ((x ▷ y)) (s7 (x) ((x ▷ y)) (x))).symm) (Eq.trans (congrR ((x ▷ y)) (congrL (((x ▷ y) ▷ (x ▷ x))) (((s3 (x) (y)).symm).symm))) ((s20 ((x ▷ y)) ((x ▷ x))).symm))))) ((s3 (x) (y)).symm)).symm)
  have s32 : ∀ x y z : α, (x ▷ (y ▷ z)) = (x ▷ ((y ▷ y) ▷ z)) := fun x y z => ((Eq.trans (((s26 (x) ((y ▷ y)) (z)).symm).symm) (Eq.trans (congrL ((x ▷ z)) ((s22 (x) (y)).symm)) ((hLD (x) (y) (z)).symm))).symm)
  have s39 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (congrR (x) (congrR (x) (((s3 (y) (y)).symm).symm))) ((s22 (x) ((y ▷ y))).symm))
  have s56 : ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ (y ▷ x)) := fun x y => ((Eq.trans (((s32 ((x ▷ (x ▷ y))) (y) (x)).symm).symm) (Eq.trans (congrL (((y ▷ y) ▷ x)) (((s39 (x) (y)).symm).symm)) ((s28 (x) ((y ▷ y))).symm))).symm)
  have s59 : ∀ x y : α, x = ((x ▷ x) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ x)) ((s2 (y) (x)).symm)).symm) (Eq.trans (congrL (((y ▷ x) ▷ x)) (congrR (x) (((hAx (x) (y)).symm).symm))) ((s56 (x) ((y ▷ x))).symm))).symm)
  have s71 : ∀ x y : α, (x ▷ x) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans ((s7 (x) (y) (x)).symm) (Eq.trans (congrL ((y ▷ (x ▷ x))) (((s3 (x) (x)).symm).symm)) ((s59 ((x ▷ x)) (y)).symm))).symm)
  exact fun x y => (s71 (x) (y))

theorem atomic_9_377 : Implies Eq9 Eq377 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((hAx (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_10_3 : Implies Eq10 Eq3 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrR (x) ((hAx (y) (x)).symm)).symm) (Eq.trans (congrR (x) (((hLD (y) (x) (x)).symm).symm)) ((hAx (x) ((y ▷ x))).symm))).symm)
  exact fun x y => (s4 (x) (y))

theorem atomic_11_3 : Implies Eq11 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (congrR (x) (((hAx (y) (x) (x)).symm).symm)) ((hAx (x) (y) ((x ▷ x))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_12_18 : Implies Eq12 Eq18 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) (y) (z))

theorem atomic_12_38 : Implies Eq12 Eq38 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_12_113 : Implies Eq12 Eq113 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s3 (x) (y) ((x ▷ x)))

theorem atomic_12_119 : Implies Eq12 Eq119 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) (y) ((x ▷ z)))

theorem atomic_12_123 : Implies Eq12 Eq123 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s3 (x) (y) ((y ▷ x)))

theorem atomic_12_129 : Implies Eq12 Eq129 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) (y) ((y ▷ z)))

theorem atomic_12_133 : Implies Eq12 Eq133 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) (y) ((z ▷ x)))

theorem atomic_12_137 : Implies Eq12 Eq137 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) (y) ((z ▷ y)))

theorem atomic_12_141 : Implies Eq12 Eq141 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) (y) ((z ▷ z)))

theorem atomic_12_145 : Implies Eq12 Eq145 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z w => (s3 (x) (y) ((z ▷ w)))

theorem atomic_12_161 : Implies Eq12 Eq161 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) ((x ▷ y)) (z))

theorem atomic_12_168 : Implies Eq12 Eq168 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s3 (x) ((y ▷ x)) (y))

theorem atomic_12_171 : Implies Eq12 Eq171 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) ((y ▷ x)) (z))

theorem atomic_12_175 : Implies Eq12 Eq175 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ y)))

theorem atomic_12_181 : Implies Eq12 Eq181 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) ((y ▷ y)) (z))

theorem atomic_12_185 : Implies Eq12 Eq185 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_12_189 : Implies Eq12 Eq189 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s3 (x) ((y ▷ z)) (y))

theorem atomic_12_197 : Implies Eq12 Eq197 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s2 (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z w => (s3 (x) ((y ▷ z)) (w))

theorem atomic_13_28 : Implies Eq13 Eq28 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((y ▷ x)) (((hAx (y) (x)).symm).symm)) ((hAx (x) ((y ▷ x))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_13_52 : Implies Eq13 Eq52 := by
  intro α _ hLD hAx
  have s5 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (x) ((x ▷ x))).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans (congrR (x) ((hAx (x) (y)).symm)) ((s5 (x)).symm)).symm)

theorem atomic_13_65 : Implies Eq13 Eq65 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((y ▷ x)) (((hAx (y) (x)).symm).symm)) ((hAx (x) ((y ▷ x))).symm)).symm)
  have s8 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ x))) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (z) (x)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)).symm)
  exact fun x y => ((Eq.trans (s8 (y) (x) (y)) ((s2 (x) (y)).symm)).symm)

theorem atomic_13_114 : Implies Eq13 Eq114 := by
  intro α _ hLD hAx
  have s5 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (x) ((x ▷ x))).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans ((hAx ((x ▷ x)) (y)).symm) ((s5 (x)).symm)).symm)

theorem atomic_13_169 : Implies Eq13 Eq169 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ y)) := fun x y => ((Eq.trans ((hLD (y) (x) (y)).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_13_176 : Implies Eq13 Eq176 := by
  intro α _ hLD hAx
  have s5 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (x) ((x ▷ x))).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans (congrL ((x ▷ y)) ((s5 (y)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_13_218 : Implies Eq13 Eq218 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((y ▷ x)) (((hAx (y) (x)).symm).symm)) ((hAx (x) ((y ▷ x))).symm)).symm)
  have s5 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (x) ((x ▷ x))).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans ((s2 ((x ▷ x)) (y)).symm) ((s5 (x)).symm)).symm)

theorem atomic_13_272 : Implies Eq13 Eq272 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((y ▷ x)) (((hAx (y) (x)).symm).symm)) ((hAx (x) ((y ▷ x))).symm)).symm)
  have s5 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (x) ((x ▷ x))).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans (congrL (x) ((s2 (x) (y)).symm)) ((s5 (x)).symm)).symm)

theorem atomic_13_280 : Implies Eq13 Eq280 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((y ▷ x)) (((hAx (y) (x)).symm).symm)) ((hAx (x) ((y ▷ x))).symm)).symm)
  have s8 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ x))) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (z) (x)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)).symm)
  have s25 : ∀ x y z : α, (x ▷ (y ▷ z)) = (((z ▷ x) ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrL (z) ((s8 (z) (x) (y)).symm)) ((s2 ((x ▷ (y ▷ z))) (z)).symm)).symm)
  exact fun x y => ((Eq.trans ((s25 (y) (x) (y)).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_13_364 : Implies Eq13 Eq364 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((y ▷ x)) (((hAx (y) (x)).symm).symm)) ((hAx (x) ((y ▷ x))).symm)).symm)
  have s5 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (x) ((x ▷ x))).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => (Eq.trans ((s5 (x)).symm) (((s2 (x) (y)).symm).symm))

theorem atomic_14_1 : Implies Eq14 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (((y ▷ x) ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hAx ((y ▷ x)) (x) (x)).symm)) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_15_7 : Implies Eq15 Eq7 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_15_126 : Implies Eq15 Eq126 := by
  intro α _ hLD hAx
  have s5 : ∀ x y z : α, (x ▷ (y ▷ z)) = (y ▷ ((y ▷ x) ▷ z)) := fun x y z => (Eq.trans (congrL ((y ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD (y) ((y ▷ x)) (z)).symm))
  exact fun x y => ((Eq.trans ((s5 (y) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_15_178 : Implies Eq15 Eq178 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ y) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_15_374 : Implies Eq15 Eq374 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ y) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s11 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((s2 (y) (x)).symm).symm)) ((hAx ((x ▷ y)) ((x ▷ x))).symm)).symm)
  exact fun x y => (s11 (x) (y))

theorem atomic_16_1 : Implies Eq16 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_17_1 : Implies Eq17 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_18_12 : Implies Eq18 Eq12 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_19_1 : Implies Eq19 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_20_1 : Implies Eq20 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_21_1 : Implies Eq21 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_22_202 : Implies Eq22 Eq202 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ (y ▷ y)) ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((hLD (x) (y) (y)).symm).symm)) ((hAx ((x ▷ y))).symm)).symm)
  have s9 : ∀ x : α, x = (((x ▷ x) ▷ (x ▷ x)) ▷ x) := fun x => ((Eq.trans (Eq.trans (congrR (((x ▷ x) ▷ (x ▷ x))) (((hAx (x)).symm).symm)) ((s2 ((x ▷ x)) (x)).symm)) ((hAx (x)).symm)).symm)
  have s16 : ∀ x : α, x = ((x ▷ (x ▷ x)) ▷ x) := fun x => ((Eq.trans (congrL (x) (((hLD (x) (x) (x)).symm).symm)) ((s9 (x)).symm)).symm)
  exact fun x => (s16 (x))

theorem atomic_22_306 : Implies Eq22 Eq306 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ (y ▷ y)) ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((hLD (x) (y) (y)).symm).symm)) ((hAx ((x ▷ y))).symm)).symm)
  have s3 : ∀ x y : α, (x ▷ ((x ▷ x) ▷ y)) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => (Eq.trans (congrL (((x ▷ x) ▷ y)) (((hAx (x)).symm).symm)) ((hLD ((x ▷ x)) (x) (y)).symm))
  have s9 : ∀ x : α, x = (((x ▷ x) ▷ (x ▷ x)) ▷ x) := fun x => ((Eq.trans (Eq.trans (congrR (((x ▷ x) ▷ (x ▷ x))) (((hAx (x)).symm).symm)) ((s2 ((x ▷ x)) (x)).symm)) ((hAx (x)).symm)).symm)
  have s16 : ∀ x : α, x = ((x ▷ (x ▷ x)) ▷ x) := fun x => ((Eq.trans (congrL (x) (((hLD (x) (x) (x)).symm).symm)) ((s9 (x)).symm)).symm)
  have s23 : ∀ x y z : α, (x ▷ (((x ▷ x) ▷ y) ▷ z)) = (((x ▷ x) ▷ (x ▷ y)) ▷ (x ▷ z)) := fun x y z => ((Eq.trans (congrL ((x ▷ z)) ((s3 (x) (y)).symm)) ((hLD (x) (((x ▷ x) ▷ y)) (z)).symm)).symm)
  have s34 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans ((congrR (x) (congrL (x) ((hAx (x)).symm))).symm) (Eq.trans ((congrR (x) (congrL (x) (congrR ((x ▷ x)) ((hAx (x)).symm)))).symm) (Eq.trans (((s23 (x) (((x ▷ x) ▷ x)) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) (congrR ((x ▷ x)) (((s3 (x) (x)).symm).symm))) ((s16 ((x ▷ x))).symm))))).symm)
  exact fun x => (s34 (x))

theorem atomic_23_3 : Implies Eq23 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (x ▷ y) := fun x y => ((Eq.trans (congrL (y) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y z : α, x = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrL (z) ((s2 (x) (y)).symm)) ((hAx (x) (z)).symm)).symm)
  have s6 : ∀ x y : α, x = (x ▷ y) := fun x y => (Eq.trans (((s3 (x) (y) (x)).symm).symm) (Eq.trans (((s3 (((x ▷ y) ▷ x)) (((x ▷ y) ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hLD ((x ▷ y)) (x) (y)).symm)) ((hAx ((x ▷ y)) (x)).symm))))
  exact fun x y => (s6 (x) (y))

theorem atomic_24_204 : Implies Eq24 Eq204 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((x ▷ y)))

theorem atomic_24_207 : Implies Eq24 Eq207 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ x)))

theorem atomic_24_210 : Implies Eq24 Eq210 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ y)))

theorem atomic_24_213 : Implies Eq24 Eq213 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_24_308 : Implies Eq24 Eq308 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((hAx (x) (y)).symm).symm)) ((hAx ((x ▷ y)) (x)).symm)).symm)
  have s4 : ∀ x y z : α, (x ▷ y) = ((x ▷ (y ▷ z)) ▷ (x ▷ y)) := fun x y z => ((Eq.trans (congrL ((x ▷ y)) (((hLD (x) (y) (z)).symm).symm)) ((hAx ((x ▷ y)) ((x ▷ z))).symm)).symm)
  have s19 : ∀ x y : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans (congrL ((x ▷ x)) (((s2 (x) (y)).symm).symm)) ((s4 (x) (x) (y)).symm)).symm)
  have s29 : ∀ x y : α, (x ▷ x) = (x ▷ (y ▷ x)) := fun x y => (Eq.trans (((s19 (x) (y)).symm).symm) ((hLD (x) (y) (x)).symm))
  exact fun x y => (s29 (x) (y))

theorem atomic_24_322 : Implies Eq24 Eq322 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((hAx (x) (y)).symm).symm)) ((hAx ((x ▷ y)) (x)).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_25_101 : Implies Eq25 Eq101 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) ((x ▷ x)) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans (congrR (x) ((hAx (x) (y)).symm)) ((s3 (x)).symm)).symm)

theorem atomic_25_159 : Implies Eq25 Eq159 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) ((x ▷ x)) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans (congrR ((x ▷ y)) ((s3 (y)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_25_211 : Implies Eq25 Eq211 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) ((x ▷ x)) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans (congrL (y) (congrR (x) ((s3 (y)).symm))) ((hAx (x) (y)).symm)).symm)

theorem atomic_25_257 : Implies Eq25 Eq257 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) ((x ▷ x)) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans ((hAx ((x ▷ x)) (y)).symm) ((s3 (x)).symm)).symm)

theorem atomic_25_262 : Implies Eq25 Eq262 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) ((x ▷ x)) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => ((Eq.trans (congrL (x) ((hAx (x) (y)).symm)) ((s3 (x)).symm)).symm)

theorem atomic_25_361 : Implies Eq25 Eq361 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) ((x ▷ x)) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x y => (Eq.trans ((s3 (x)).symm) (((hAx (x) (y)).symm).symm))

theorem atomic_26_3 : Implies Eq26 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) (((x ▷ y) ▷ x))).symm).symm) (Eq.trans ((hLD ((x ▷ y)) (x) (x)).symm) ((hAx (x) (y) ((x ▷ x))).symm))).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_27_165 : Implies Eq27 Eq165 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  exact fun x y => ((Eq.trans (congrR ((y ▷ x)) ((s2 (x)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_27_217 : Implies Eq27 Eq217 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  exact fun x y => ((Eq.trans (congrL (x) (congrR (y) ((s2 (x)).symm))) ((hAx (x) (y)).symm)).symm)

theorem atomic_27_259 : Implies Eq27 Eq259 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((x ▷ y)))

theorem atomic_27_269 : Implies Eq27 Eq269 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ x)))

theorem atomic_27_279 : Implies Eq27 Eq279 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ y)))

theorem atomic_27_289 : Implies Eq27 Eq289 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_27_332 : Implies Eq27 Eq332 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s5 : ∀ x y z : α, (x ▷ ((y ▷ x) ▷ z)) = ((y ▷ x) ▷ (x ▷ z)) := fun x y z => (Eq.trans (congrL (((y ▷ x) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD ((y ▷ x)) (x) (z)).symm))
  have s7 : ∀ x y : α, (x ▷ y) = (((x ▷ y) ▷ x) ▷ y) := fun x y => ((Eq.trans ((congrR (((x ▷ y) ▷ x)) ((hAx (y) (x)).symm)).symm) (Eq.trans ((hLD ((x ▷ y)) (x) (y)).symm) ((s2 ((x ▷ y))).symm))).symm)
  have s8 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s2 (x)).symm).symm)) ((hLD (x) (y) (x)).symm)).symm)
  have s10 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s15 : ∀ x y z : α, ((x ▷ y) ▷ (((x ▷ y) ▷ x) ▷ z)) = (((x ▷ y) ▷ x) ▷ (y ▷ z)) := fun x y z => (Eq.trans (congrL ((((x ▷ y) ▷ x) ▷ z)) (((s7 (x) (y)).symm).symm)) ((hLD (((x ▷ y) ▷ x)) (y) (z)).symm))
  have s22 : ∀ x y : α, (x ▷ y) = (((y ▷ x) ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) ((s8 (y) (x)).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  have s23 : ∀ x y : α, (x ▷ (y ▷ x)) = ((y ▷ x) ▷ (x ▷ (y ▷ x))) := fun x y => (Eq.trans (congrL ((y ▷ x)) (((hAx (x) (y)).symm).symm)) ((s8 ((y ▷ x)) (x)).symm))
  have s25 : ∀ x y : α, (x ▷ (y ▷ (x ▷ y))) = (((x ▷ y) ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((s8 ((x ▷ y)) (x)).symm) ((hLD (x) (y) ((x ▷ y))).symm)).symm)
  have s33 : ∀ x y : α, (x ▷ y) = ((x ▷ (y ▷ x)) ▷ y) := fun x y => ((Eq.trans (congrL (y) (((s8 (x) (y)).symm).symm)) ((s7 (x) (y)).symm)).symm)
  have s34 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ ((y ▷ x) ▷ y)) ▷ x) := fun x y => (Eq.trans (congrR (x) (((s7 (y) (x)).symm).symm)) (s8 (x) (((y ▷ x) ▷ y))))
  have s45 : ∀ x y : α, (x ▷ y) = (((x ▷ y) ▷ (x ▷ (y ▷ x))) ▷ y) := fun x y => ((Eq.trans (Eq.trans (congrL (y) (congrL ((x ▷ (y ▷ x))) (((s33 (x) (y)).symm).symm))) ((s7 ((x ▷ (y ▷ x))) (y)).symm)) ((s33 (x) (y)).symm)).symm)
  have s106 : ∀ x y z : α, (x ▷ ((y ▷ x) ▷ z)) = ((x ▷ (y ▷ x)) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((congrL ((x ▷ z)) ((s23 (x) (y)).symm)).symm) (Eq.trans (congrL ((x ▷ z)) ((s23 (x) (y)).symm)) ((hLD (x) ((y ▷ x)) (z)).symm))).symm)
  have s107 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ x))) = ((x ▷ y) ▷ (x ▷ (z ▷ x))) := fun x y z => ((Eq.trans ((congrR ((x ▷ y)) ((s23 (x) (z)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s23 (x) (z)).symm)) ((hLD (x) (y) ((z ▷ x))).symm))).symm)
  have s119 : ∀ x y : α, (x ▷ y) = ((x ▷ (y ▷ (y ▷ x))) ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((s10 (x) (y) (y) (x)).symm)).symm) (Eq.trans (congrL (y) (congrR ((x ▷ y)) ((hLD (x) (y) (x)).symm))) ((s45 (x) (y)).symm))).symm)
  have s128 : ∀ x y : α, ((x ▷ y) ▷ x) = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans ((congrL (x) (congrR (x) ((s7 (x) (y)).symm))).symm) (Eq.trans (congrL (x) (((s5 (x) ((x ▷ y)) (y)).symm).symm)) ((s7 ((x ▷ y)) (x)).symm))).symm)
  have s129 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ (y ▷ (x ▷ y))) := fun x y => (Eq.trans (Eq.trans (congrR (x) (((s7 (x) (y)).symm).symm)) (s5 (x) ((x ▷ y)) (y))) ((s25 (x) (y)).symm))
  have s137 : ∀ x y : α, (x ▷ (x ▷ y)) = ((y ▷ x) ▷ (x ▷ y)) := fun x y => (Eq.trans (((s129 (x) (y)).symm).symm) (Eq.trans (congrR (x) (((s8 (y) (x)).symm).symm)) (s5 (x) (y) (y))))
  have s139 : ∀ x y z : α, (x ▷ ((y ▷ x) ▷ z)) = (x ▷ (((x ▷ y) ▷ x) ▷ z)) := fun x y z => (Eq.trans (((s106 (x) (y) (z)).symm).symm) (Eq.trans (congrL ((x ▷ z)) (((s8 (x) (y)).symm).symm)) ((s5 (x) ((x ▷ y)) (z)).symm)))
  have s142 : ∀ x y : α, (x ▷ (y ▷ x)) = (x ▷ ((x ▷ y) ▷ x)) := fun x y => (Eq.trans (((s34 (x) (y)).symm).symm) (Eq.trans ((congrL (x) ((s139 (x) (y) (y)).symm)).symm) (Eq.trans (((s128 (x) ((((x ▷ y) ▷ x) ▷ y))).symm).symm) (Eq.trans (congrL (x) (congrR (x) (((s5 (x) ((x ▷ y)) (y)).symm).symm))) ((s34 (x) ((x ▷ y))).symm)))))
  have s170 : ∀ x y z : α, ((x ▷ y) ▷ (z ▷ (y ▷ x))) = (((x ▷ y) ▷ z) ▷ (y ▷ (y ▷ x))) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((s137 (y) (x)).symm).symm)) ((hLD ((x ▷ y)) (z) ((y ▷ x))).symm)).symm)
  have s175 : ∀ x y : α, (x ▷ (x ▷ y)) = (y ▷ (x ▷ (x ▷ y))) := fun x y => ((Eq.trans (((s107 (y) (x) (x)).symm).symm) (Eq.trans (((s170 (y) (x) (y)).symm).symm) (Eq.trans ((s15 (y) (x) ((x ▷ y))).symm) (Eq.trans (congrR ((y ▷ x)) ((s22 (x) (y)).symm)) ((s137 (x) (y)).symm))))).symm)
  have s196 : ∀ x y : α, (x ▷ y) = (y ▷ (x ▷ y)) := fun x y => (Eq.trans (Eq.trans (((s119 (x) (y)).symm).symm) (Eq.trans (congrL (y) ((s175 (y) (x)).symm)) ((s8 (y) ((y ▷ x))).symm))) ((s142 (y) (x)).symm))
  exact fun x y => (s196 (x) (y))

theorem atomic_28_13 : Implies Eq28 Eq13 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((hAx (y) (x)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_29_1 : Implies Eq29 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) ((x ▷ (x ▷ y))) (x)).symm).symm) (Eq.trans (congrL (x) ((hAx ((x ▷ y)) (x) (x)).symm)) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_30_210 : Implies Eq30 Eq210 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (y) (z) (z)).symm).symm)) ((hAx (x) ((y ▷ z))).symm)).symm)
  exact fun x y => (s3 (x) (x) (y))

theorem atomic_30_217 : Implies Eq30 Eq217 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (y) (z) (z)).symm).symm)) ((hAx (x) ((y ▷ z))).symm)).symm)
  exact fun x y => (s3 (x) (y) (x))

theorem atomic_30_220 : Implies Eq30 Eq220 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (((hLD (x) (x) (y)).symm).symm) ((hAx ((x ▷ y)) (x)).symm)).symm)
  have s3 : ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (y) (z) (z)).symm).symm)) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s8 : ∀ x y z w : α, x = ((y ▷ (z ▷ (w ▷ w))) ▷ x) := fun x y z w => ((Eq.trans (congrL (x) (congrR (y) (((hLD (z) (w) (w)).symm).symm))) ((s3 (x) (y) ((z ▷ w))).symm)).symm)
  have s12 : ∀ x y z : α, (x ▷ (y ▷ z)) = (x ▷ ((x ▷ y) ▷ (x ▷ z))) := fun x y z => ((Eq.trans (congrR (x) ((hLD (x) (y) (z)).symm)) ((s2 (x) ((y ▷ z))).symm)).symm)
  have s27 : ∀ x y z : α, x = ((y ▷ (z ▷ y)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((s12 (y) (z) (y)).symm).symm)) ((s8 (x) (y) ((y ▷ z)) (y)).symm)).symm)
  exact fun x y => (s27 (x) (y) (x))

theorem atomic_30_230 : Implies Eq30 Eq230 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (y) (z) (z)).symm).symm)) ((hAx (x) ((y ▷ z))).symm)).symm)
  exact fun x y => (s3 (x) (y) (y))

theorem atomic_30_241 : Implies Eq30 Eq241 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (((hLD (x) (x) (y)).symm).symm) ((hAx ((x ▷ y)) (x)).symm)).symm)
  have s3 : ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (y) (z) (z)).symm).symm)) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s8 : ∀ x y z w : α, x = ((y ▷ (z ▷ (w ▷ w))) ▷ x) := fun x y z w => ((Eq.trans (congrL (x) (congrR (y) (((hLD (z) (w) (w)).symm).symm))) ((s3 (x) (y) ((z ▷ w))).symm)).symm)
  have s12 : ∀ x y z : α, (x ▷ (y ▷ z)) = (x ▷ ((x ▷ y) ▷ (x ▷ z))) := fun x y z => ((Eq.trans (congrR (x) ((hLD (x) (y) (z)).symm)) ((s2 (x) ((y ▷ z))).symm)).symm)
  have s27 : ∀ x y z : α, x = ((y ▷ (z ▷ y)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((s12 (y) (z) (y)).symm).symm)) ((s8 (x) (y) ((y ▷ z)) (y)).symm)).symm)
  exact fun x y z => (s27 (x) (y) (z))

theorem atomic_30_245 : Implies Eq30 Eq245 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = ((y ▷ (z ▷ z)) ▷ x) := fun x y z => ((Eq.trans (congrL (x) (((hLD (y) (z) (z)).symm).symm)) ((hAx (x) ((y ▷ z))).symm)).symm)
  exact fun x y z => (s3 (x) (y) (z))

theorem atomic_30_322 : Implies Eq30 Eq322 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (((hLD (x) (x) (y)).symm).symm) ((hAx ((x ▷ y)) (x)).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_31_1 : Implies Eq31 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_32_1 : Implies Eq32 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_33_4 : Implies Eq33 Eq4 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ x) := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) (Eq.trans (((hAx (((x ▷ x) ▷ x)) ((x ▷ x)) (y)).symm).symm) (Eq.trans ((hLD ((x ▷ x)) (y) (x)).symm) ((hAx ((y ▷ x)) (x) (x)).symm))))
  exact fun x y => (s2 (x) (y))

theorem atomic_34_1 : Implies Eq34 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_35_1 : Implies Eq35 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_36_1 : Implies Eq36 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_37_41 : Implies Eq37 Eq41 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans ((hAx (x) (y)).symm) (hAx (x) (z)))
  exact fun x y z => (s2 (x) (y) (z))

theorem atomic_37_321 : Implies Eq37 Eq321 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans ((hAx (x) (y)).symm) (hAx (x) (z)))
  exact fun x y => (s2 (x) (y) ((x ▷ x)))

theorem atomic_37_323 : Implies Eq37 Eq323 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans ((hAx (x) (y)).symm) (hAx (x) (z)))
  exact fun x y z => (s2 (x) (y) ((x ▷ z)))

theorem atomic_37_327 : Implies Eq37 Eq327 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans ((hAx (x) (y)).symm) (hAx (x) (z)))
  exact fun x y z => (s2 (x) (y) ((z ▷ x)))

theorem atomic_37_328 : Implies Eq37 Eq328 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans ((hAx (x) (y)).symm) (hAx (x) (z)))
  exact fun x y z => (s2 (x) (y) ((z ▷ y)))

theorem atomic_37_329 : Implies Eq37 Eq329 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans ((hAx (x) (y)).symm) (hAx (x) (z)))
  exact fun x y z => (s2 (x) (y) ((z ▷ z)))

theorem atomic_37_330 : Implies Eq37 Eq330 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (x ▷ z) := fun x y z => (Eq.trans ((hAx (x) (y)).symm) (hAx (x) (z)))
  exact fun x y z w => (s2 (x) (y) ((z ▷ w)))

theorem atomic_37_362 : Implies Eq37 Eq362 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((hLD (x) (y) (z)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans ((hAx ((x ▷ y)) (z)).symm) (hLD ((x ▷ y)) (x) (y))) ((s4 ((x ▷ y)) (x) (y)).symm)) ((s4 (x) (y) (y)).symm)).symm)
  exact fun x y z => (s7 (x) (y) (z))

theorem atomic_37_373 : Implies Eq37 Eq373 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((hLD (x) (y) (z)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans ((hAx ((x ▷ y)) (z)).symm) (hLD ((x ▷ y)) (x) (y))) ((s4 ((x ▷ y)) (x) (y)).symm)) ((s4 (x) (y) (y)).symm)).symm)
  exact fun x y => (Eq.trans ((hAx (x) (y)).symm) (((s7 (x) (x) (x)).symm).symm))

theorem atomic_37_375 : Implies Eq37 Eq375 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((hLD (x) (y) (z)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans ((hAx ((x ▷ y)) (z)).symm) (hLD ((x ▷ y)) (x) (y))) ((s4 ((x ▷ y)) (x) (y)).symm)) ((s4 (x) (y) (y)).symm)).symm)
  exact fun x y z => (Eq.trans ((hAx (x) (y)).symm) (((s7 (x) (x) (z)).symm).symm))

theorem atomic_37_378 : Implies Eq37 Eq378 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((hLD (x) (y) (z)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans ((hAx ((x ▷ y)) (z)).symm) (hLD ((x ▷ y)) (x) (y))) ((s4 ((x ▷ y)) (x) (y)).symm)) ((s4 (x) (y) (y)).symm)).symm)
  exact fun x y z => (Eq.trans ((hAx (x) (y)).symm) (((s7 (x) (y) (z)).symm).symm))

theorem atomic_37_379 : Implies Eq37 Eq379 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((hLD (x) (y) (z)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans ((hAx ((x ▷ y)) (z)).symm) (hLD ((x ▷ y)) (x) (y))) ((s4 ((x ▷ y)) (x) (y)).symm)) ((s4 (x) (y) (y)).symm)).symm)
  exact fun x y z => (Eq.trans ((hAx (x) (y)).symm) (((s7 (x) (z) (x)).symm).symm))

theorem atomic_37_381 : Implies Eq37 Eq381 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((hLD (x) (y) (z)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans ((hAx ((x ▷ y)) (z)).symm) (hLD ((x ▷ y)) (x) (y))) ((s4 ((x ▷ y)) (x) (y)).symm)) ((s4 (x) (y) (y)).symm)).symm)
  exact fun x y z => (Eq.trans ((hAx (x) (y)).symm) (((s7 (x) (z) (z)).symm).symm))

theorem atomic_37_382 : Implies Eq37 Eq382 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((hLD (x) (y) (z)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ x) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans ((hAx ((x ▷ y)) (z)).symm) (hLD ((x ▷ y)) (x) (y))) ((s4 ((x ▷ y)) (x) (y)).symm)) ((s4 (x) (y) (y)).symm)).symm)
  exact fun x y z w => (Eq.trans ((hAx (x) (y)).symm) (((s7 (x) (z) (w)).symm).symm))

theorem atomic_38_44 : Implies Eq38 Eq44 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((hAx (y) (x)).symm) (hAx (y) (z)))
  exact fun x y z => (s2 (x) (y) (z))

theorem atomic_38_369 : Implies Eq38 Eq369 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_38_380 : Implies Eq38 Eq380 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((hAx (y) (x)).symm) (hAx (y) (z)))
  exact fun x y z => (s2 (x) (y) ((x ▷ z)))

theorem atomic_38_387 : Implies Eq38 Eq387 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((hAx (y) (x)).symm) (hAx (y) (z)))
  exact fun x y => (s2 (x) (y) ((y ▷ y)))

theorem atomic_38_390 : Implies Eq38 Eq390 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((hAx (y) (x)).symm) (hAx (y) (z)))
  exact fun x y z => (s2 (x) (y) ((y ▷ z)))

theorem atomic_38_394 : Implies Eq38 Eq394 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((hAx (y) (x)).symm) (hAx (y) (z)))
  exact fun x y z => (s2 (x) (y) ((z ▷ x)))

theorem atomic_38_398 : Implies Eq38 Eq398 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((hAx (y) (x)).symm) (hAx (y) (z)))
  exact fun x y z => (s2 (x) (y) ((z ▷ y)))

theorem atomic_38_402 : Implies Eq38 Eq402 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((hAx (y) (x)).symm) (hAx (y) (z)))
  exact fun x y z => (s2 (x) (y) ((z ▷ z)))

theorem atomic_38_406 : Implies Eq38 Eq406 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((hAx (y) (x)).symm) (hAx (y) (z)))
  exact fun x y z w => (s2 (x) (y) ((z ▷ w)))

theorem atomic_39_309 : Implies Eq39 Eq309 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ z)) := fun x y z => ((Eq.trans (((hLD (y) (z) (z)).symm).symm) (hAx ((y ▷ z)) (x))).symm)
  exact fun x y => (s3 (x) (x) (y))

theorem atomic_39_311 : Implies Eq39 Eq311 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ z)) := fun x y z => ((Eq.trans (((hLD (y) (z) (z)).symm).symm) (hAx ((y ▷ z)) (x))).symm)
  exact fun x y => (s3 (x) (y) (x))

theorem atomic_39_312 : Implies Eq39 Eq312 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ z)) := fun x y z => ((Eq.trans (((hLD (y) (z) (z)).symm).symm) (hAx ((y ▷ z)) (x))).symm)
  have s16 : ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ y)) := fun x y z => (Eq.trans (((s3 (x) ((y ▷ z)) (y)).symm).symm) ((hLD (y) (z) (y)).symm))
  exact fun x y => (s16 (x) (y) (x))

theorem atomic_39_315 : Implies Eq39 Eq315 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ z)) := fun x y z => ((Eq.trans (((hLD (y) (z) (z)).symm).symm) (hAx ((y ▷ z)) (x))).symm)
  exact fun x y => (s3 (x) (y) (y))

theorem atomic_39_318 : Implies Eq39 Eq318 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ z)) := fun x y z => ((Eq.trans (((hLD (y) (z) (z)).symm).symm) (hAx ((y ▷ z)) (x))).symm)
  have s16 : ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ y)) := fun x y z => (Eq.trans (((s3 (x) ((y ▷ z)) (y)).symm).symm) ((hLD (y) (z) (y)).symm))
  exact fun x y z => (s16 (x) (y) (z))

theorem atomic_39_319 : Implies Eq39 Eq319 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ x) = (y ▷ (z ▷ z)) := fun x y z => ((Eq.trans (((hLD (y) (z) (z)).symm).symm) (hAx ((y ▷ z)) (x))).symm)
  exact fun x y z => (s3 (x) (y) (z))

theorem atomic_40_37 : Implies Eq40 Eq37 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_40_43 : Implies Eq40 Eq43 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) (y) (z))

theorem atomic_40_45 : Implies Eq40 Eq45 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) (z) (w))

theorem atomic_40_331 : Implies Eq40 Eq331 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  exact fun x y => (s6 (x) (y) (y) (x))

theorem atomic_40_333 : Implies Eq40 Eq333 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) (y) ((x ▷ z)))

theorem atomic_40_334 : Implies Eq40 Eq334 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y => (s15 (x) (y) (y) ((y ▷ x)))

theorem atomic_40_335 : Implies Eq40 Eq335 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  exact fun x y => (s6 (x) (y) (y) (y))

theorem atomic_40_336 : Implies Eq40 Eq336 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) (y) ((y ▷ z)))

theorem atomic_40_337 : Implies Eq40 Eq337 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) (y) ((z ▷ x)))

theorem atomic_40_339 : Implies Eq40 Eq339 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  exact fun x y z => (s6 (x) (y) (y) (z))

theorem atomic_40_340 : Implies Eq40 Eq340 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) (y) ((z ▷ w)))

theorem atomic_40_341 : Implies Eq40 Eq341 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  exact fun x y z => (s6 (x) (y) (z) (x))

theorem atomic_40_343 : Implies Eq40 Eq343 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) (z) ((x ▷ z)))

theorem atomic_40_344 : Implies Eq40 Eq344 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) (z) ((x ▷ w)))

theorem atomic_40_345 : Implies Eq40 Eq345 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) (z) ((y ▷ x)))

theorem atomic_40_347 : Implies Eq40 Eq347 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) (z) ((y ▷ z)))

theorem atomic_40_348 : Implies Eq40 Eq348 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) (z) ((y ▷ w)))

theorem atomic_40_349 : Implies Eq40 Eq349 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) (z) ((z ▷ x)))

theorem atomic_40_351 : Implies Eq40 Eq351 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  exact fun x y z => (s6 (x) (y) (z) (z))

theorem atomic_40_352 : Implies Eq40 Eq352 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) (z) ((z ▷ w)))

theorem atomic_40_353 : Implies Eq40 Eq353 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) (z) ((w ▷ x)))

theorem atomic_40_355 : Implies Eq40 Eq355 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) (z) ((w ▷ z)))

theorem atomic_40_356 : Implies Eq40 Eq356 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  exact fun x y z w => (s6 (x) (y) (z) (w))

theorem atomic_40_357 : Implies Eq40 Eq357 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w u => (s15 (x) (y) (z) ((w ▷ u)))

theorem atomic_40_365 : Implies Eq40 Eq365 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ x)) (z))

theorem atomic_40_383 : Implies Eq40 Eq383 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y => (s15 (x) (y) ((y ▷ x)) (x))

theorem atomic_40_385 : Implies Eq40 Eq385 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((y ▷ x)) (z))

theorem atomic_40_388 : Implies Eq40 Eq388 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((y ▷ y)) (z))

theorem atomic_40_389 : Implies Eq40 Eq389 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((y ▷ z)) (x))

theorem atomic_40_391 : Implies Eq40 Eq391 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((y ▷ z)) (z))

theorem atomic_40_392 : Implies Eq40 Eq392 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) ((y ▷ z)) (w))

theorem atomic_40_393 : Implies Eq40 Eq393 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((z ▷ x)) (x))

theorem atomic_40_395 : Implies Eq40 Eq395 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((z ▷ x)) (z))

theorem atomic_40_396 : Implies Eq40 Eq396 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) ((z ▷ x)) (w))

theorem atomic_40_397 : Implies Eq40 Eq397 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((z ▷ y)) (x))

theorem atomic_40_399 : Implies Eq40 Eq399 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((z ▷ y)) (z))

theorem atomic_40_400 : Implies Eq40 Eq400 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) ((z ▷ y)) (w))

theorem atomic_40_401 : Implies Eq40 Eq401 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((z ▷ z)) (x))

theorem atomic_40_403 : Implies Eq40 Eq403 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z => (s15 (x) (y) ((z ▷ z)) (z))

theorem atomic_40_404 : Implies Eq40 Eq404 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) ((z ▷ z)) (w))

theorem atomic_40_405 : Implies Eq40 Eq405 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) ((z ▷ w)) (x))

theorem atomic_40_407 : Implies Eq40 Eq407 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) ((z ▷ w)) (z))

theorem atomic_40_408 : Implies Eq40 Eq408 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w => (s15 (x) (y) ((z ▷ w)) (w))

theorem atomic_40_409 : Implies Eq40 Eq409 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, (x ▷ y) = (z ▷ (w ▷ w)) := fun x y z w => (Eq.trans ((hAx ((z ▷ w)) (x) (y)).symm) ((hLD (z) (w) (w)).symm))
  have s15 : ∀ x y z w : α, (x ▷ y) = (z ▷ w) := fun x y z w => (Eq.trans ((hAx ((x ▷ x)) (x) (y)).symm) ((s6 (z) (w) ((x ▷ x)) (x)).symm))
  exact fun x y z w u => (s15 (x) (y) ((z ▷ w)) (u))

theorem atomic_41_37 : Implies Eq41 Eq37 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_42_0 : Implies Eq42 Eq0 := by
  intro α _ hLD hAx
  exact fun x => rfl

theorem atomic_43_40 : Implies Eq43 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (Eq.trans (hAx (x) (x) (y)) (hAx (x) (y) (z)))

theorem atomic_44_38 : Implies Eq44 Eq38 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (x) (y))

theorem atomic_45_40 : Implies Eq45 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (x) (y) (z))

theorem atomic_46_358 : Implies Eq46 Eq358 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ (x ▷ (y ▷ (y ▷ y)))) := fun x y => (Eq.trans (congrR (x) (((hAx (y)).symm).symm)) (hLD (x) (y) ((y ▷ (y ▷ y)))))
  have s15 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x)).symm).symm)) ((s4 (x) (x)).symm)).symm)
  exact fun x => (s15 (x))

theorem atomic_47_2 : Implies Eq47 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrR (x) (((hAx (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  exact fun x => (s2 (x))

theorem atomic_48_46 : Implies Eq48 Eq46 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_49_8 : Implies Eq49 Eq8 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ (x ▷ x)) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx ((x ▷ x)) (x)).symm).symm)) ((hAx ((x ▷ x)) ((x ▷ x))).symm)).symm)
  have s19 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => (Eq.trans (((s2 (x)).symm).symm) ((hLD (x) (x) (x)).symm))
  have s21 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s19 (x)).symm).symm) (Eq.trans (congrR (x) (((s19 (x)).symm).symm)) ((hAx (x) (x)).symm))).symm)
  have s23 : ∀ x y : α, x = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrR (x) (congrR (x) (((s21 (y)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s23 (x) (y))

theorem atomic_50_8 : Implies Eq50 Eq8 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrR (x) (congrR (x) (((hAx (y) (x) (x)).symm).symm))) ((hAx (x) (y) ((y ▷ (x ▷ x)))).symm)).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_51_48 : Implies Eq51 Eq48 := by
  intro α _ hLD hAx
  have s5 : ∀ x y : α, x = (x ▷ (x ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR (x) (((hLD (x) (y) (x)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  exact fun x y => (s5 (x) (y))

theorem atomic_51_54 : Implies Eq51 Eq54 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (x) (y) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR (x) ((hLD (y) (x) (x)).symm)) ((hAx (x) (y)).symm)).symm)
  have s9 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ (x ▷ x)))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ (x ▷ x)))).symm)).symm)
  have s11 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s15 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s2 (y)).symm)).symm) (Eq.trans (congrR (x) ((s2 (y)).symm)) (hLD (x) (y) (y))))
  have s25 : ∀ x y z : α, (x ▷ ((x ▷ y) ▷ z)) = ((x ▷ y) ▷ ((x ▷ (x ▷ x)) ▷ z)) := fun x y z => (Eq.trans (congrL (((x ▷ y) ▷ z)) (((s3 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) ((x ▷ (x ▷ x))) (z)).symm))
  have s32 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s4 (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  have s35 : ∀ x y z : α, ((x ▷ y) ▷ (z ▷ y)) = (((x ▷ y) ▷ z) ▷ (x ▷ y)) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((s32 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) (z) (y)).symm)).symm)
  have s41 : ∀ x y : α, ((x ▷ y) ▷ x) = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((s9 (x) ((x ▷ y)) (x)).symm) (Eq.trans (congrL (((x ▷ y) ▷ (x ▷ (x ▷ x)))) (((s3 (x) (y)).symm).symm)) ((s15 ((x ▷ y)) ((x ▷ (x ▷ x)))).symm))) ((s11 (x) (y) ((x ▷ x)) ((x ▷ x))).symm)) (s9 (x) (y) ((x ▷ x)))).symm)
  have s51 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (Eq.trans (Eq.trans (Eq.trans (((s15 (x) (y)).symm).symm) (Eq.trans (((s35 (x) (y) (x)).symm).symm) (Eq.trans (congrL ((x ▷ y)) (congrR ((x ▷ y)) (((s3 (x) (y)).symm).symm))) ((s41 ((x ▷ y)) ((x ▷ (x ▷ x)))).symm)))) ((s35 (x) (y) ((x ▷ (x ▷ x)))).symm)) ((s25 (x) (y) (y)).symm)) (congrR (x) ((s32 (x) (y)).symm))).symm)
  have s56 : ∀ x y : α, x = (x ▷ (y ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR (x) (((s51 (y) (x)).symm).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s56 (x) (y))

theorem atomic_51_57 : Implies Eq51 Eq57 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (x) (y) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR (x) ((hLD (y) (x) (x)).symm)) ((hAx (x) (y)).symm)).symm)
  have s5 : ∀ x y : α, x = (x ▷ (x ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR (x) (((hLD (x) (y) (x)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s9 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ (x ▷ x)))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ (x ▷ x)))).symm)).symm)
  have s11 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s15 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s2 (y)).symm)).symm) (Eq.trans (congrR (x) ((s2 (y)).symm)) (hLD (x) (y) (y))))
  have s17 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s2 (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s2 (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s32 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s4 (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  have s35 : ∀ x y z : α, ((x ▷ y) ▷ (z ▷ y)) = (((x ▷ y) ▷ z) ▷ (x ▷ y)) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((s32 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) (z) (y)).symm)).symm)
  have s41 : ∀ x y : α, ((x ▷ y) ▷ x) = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((s9 (x) ((x ▷ y)) (x)).symm) (Eq.trans (congrL (((x ▷ y) ▷ (x ▷ (x ▷ x)))) (((s3 (x) (y)).symm).symm)) ((s15 ((x ▷ y)) ((x ▷ (x ▷ x)))).symm))) ((s11 (x) (y) ((x ▷ x)) ((x ▷ x))).symm)) (s9 (x) (y) ((x ▷ x)))).symm)
  have s43 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (y ▷ y)) := fun x y => ((Eq.trans (((s35 (x) (y) (y)).symm).symm) (Eq.trans (congrL ((x ▷ y)) ((s32 (x) (y)).symm)) ((s15 (x) (y)).symm))).symm)
  have s50 : ∀ x y : α, (x ▷ x) = ((x ▷ (y ▷ x)) ▷ x) := fun x y => (Eq.trans (Eq.trans (Eq.trans (congrL (x) (((s5 (x) (y)).symm).symm)) (s41 (x) ((x ▷ (y ▷ x))))) ((s41 (x) ((x ▷ (y ▷ x)))).symm)) ((s41 (x) ((y ▷ x))).symm))
  have s82 : ∀ x y : α, (x ▷ (x ▷ x)) = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans ((congrR (x) ((s32 (y) (x)).symm)).symm) (Eq.trans (((s17 (x) ((y ▷ x))).symm).symm) (Eq.trans (((s43 ((x ▷ (y ▷ x))) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((s50 (x) (y)).symm)) ((s15 (x) (x)).symm))))).symm)
  have s91 : ∀ x y z : α, x = (x ▷ (y ▷ (z ▷ x))) := fun x y z => (Eq.trans (((s3 (x) (y)).symm).symm) (Eq.trans (congrR ((x ▷ y)) (((s82 (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)))
  exact fun x y z => (s91 (x) (y) (z))

theorem atomic_51_360 : Implies Eq51 Eq360 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (x) (y) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR (x) ((hLD (y) (x) (x)).symm)) ((hAx (x) (y)).symm)).symm)
  have s5 : ∀ x y : α, x = (x ▷ (x ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR (x) (((hLD (x) (y) (x)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s9 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ (x ▷ x)))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ (x ▷ x)))).symm)).symm)
  have s11 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s15 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s2 (y)).symm)).symm) (Eq.trans (congrR (x) ((s2 (y)).symm)) (hLD (x) (y) (y))))
  have s17 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s2 (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s2 (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s32 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s4 (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  have s35 : ∀ x y z : α, ((x ▷ y) ▷ (z ▷ y)) = (((x ▷ y) ▷ z) ▷ (x ▷ y)) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((s32 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) (z) (y)).symm)).symm)
  have s41 : ∀ x y : α, ((x ▷ y) ▷ x) = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((s9 (x) ((x ▷ y)) (x)).symm) (Eq.trans (congrL (((x ▷ y) ▷ (x ▷ (x ▷ x)))) (((s3 (x) (y)).symm).symm)) ((s15 ((x ▷ y)) ((x ▷ (x ▷ x)))).symm))) ((s11 (x) (y) ((x ▷ x)) ((x ▷ x))).symm)) (s9 (x) (y) ((x ▷ x)))).symm)
  have s43 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (y ▷ y)) := fun x y => ((Eq.trans (((s35 (x) (y) (y)).symm).symm) (Eq.trans (congrL ((x ▷ y)) ((s32 (x) (y)).symm)) ((s15 (x) (y)).symm))).symm)
  have s47 : ∀ x y z : α, ((x ▷ (y ▷ z)) ▷ x) = (((x ▷ y) ▷ (x ▷ z)) ▷ x) := fun x y z => ((Eq.trans (Eq.trans (congrL (x) ((hLD (x) (y) (z)).symm)) (s41 (x) ((y ▷ z)))) ((s41 (x) ((y ▷ z))).symm)).symm)
  have s50 : ∀ x y : α, (x ▷ x) = ((x ▷ (y ▷ x)) ▷ x) := fun x y => (Eq.trans (Eq.trans (Eq.trans (congrL (x) (((s5 (x) (y)).symm).symm)) (s41 (x) ((x ▷ (y ▷ x))))) ((s41 (x) ((x ▷ (y ▷ x)))).symm)) ((s41 (x) ((y ▷ x))).symm))
  have s82 : ∀ x y : α, (x ▷ (x ▷ x)) = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans ((congrR (x) ((s32 (y) (x)).symm)).symm) (Eq.trans (((s17 (x) ((y ▷ x))).symm).symm) (Eq.trans (((s43 ((x ▷ (y ▷ x))) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((s50 (x) (y)).symm)) ((s15 (x) (x)).symm))))).symm)
  have s87 : ∀ x y z : α, x = ((x ▷ y) ▷ (x ▷ (z ▷ x))) := fun x y z => ((Eq.trans (Eq.trans (congrR ((x ▷ y)) ((s82 (x) (z)).symm)) ((hLD (x) (y) ((x ▷ x))).symm)) ((hAx (x) (y)).symm)).symm)
  have s91 : ∀ x y z : α, x = (x ▷ (y ▷ (z ▷ x))) := fun x y z => (Eq.trans (((s3 (x) (y)).symm).symm) (Eq.trans (congrR ((x ▷ y)) (((s82 (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)))
  have s101 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ (w ▷ x)))) = ((x ▷ y) ▷ x) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) (((s91 (x) (z) (w)).symm).symm)) ((hLD (x) (y) ((z ▷ (w ▷ x)))).symm)).symm)
  have s112 : ∀ x y : α, (x ▷ x) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (Eq.trans (Eq.trans ((congrL (x) ((s91 (x) (y) (x)).symm)).symm) (Eq.trans (((s47 (x) (y) ((x ▷ x))).symm).symm) (Eq.trans (congrR (((x ▷ y) ▷ (x ▷ (x ▷ x)))) (((s87 (x) (y) (x)).symm).symm)) ((s15 ((x ▷ y)) ((x ▷ (x ▷ x)))).symm)))) ((s11 (x) (y) ((x ▷ x)) ((x ▷ x))).symm)) (s101 (x) (y) ((x ▷ x)) (x)))
  exact fun x y => (s112 (x) (y))

theorem atomic_51_377 : Implies Eq51 Eq377 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR (x) ((hLD (y) (x) (x)).symm)) ((hAx (x) (y)).symm)).symm)
  have s32 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s4 (y) (x)).symm).symm)) ((hAx ((x ▷ y)) (y)).symm)).symm)
  exact fun x y => (s32 (x) (y))

theorem atomic_52_2 : Implies Eq52 Eq2 := by
  intro α _ hLD hAx
  have s6 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrR (x) (((hLD (x) (x) ((x ▷ x))).symm).symm)) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x => (s6 (x))

theorem atomic_52_104 : Implies Eq52 Eq104 := by
  intro α _ hLD hAx
  have s6 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrR (x) (((hLD (x) (x) ((x ▷ x))).symm).symm)) ((hAx (x) ((x ▷ x))).symm))).symm)
  have s15 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s6 (x)).symm).symm)) ((hLD (x) (y) (x)).symm)).symm)
  have s18 : ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ y)) := fun x y => ((Eq.trans (congrR (x) ((s15 (y) (x)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s18 (x) (y))

theorem atomic_53_3 : Implies Eq53 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (congrR (x) (((hAx (y) (x) (x)).symm).symm)) ((hAx (x) (y) ((y ▷ x))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_54_46 : Implies Eq54 Eq46 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_54_374 : Implies Eq54 Eq374 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s4 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ (y ▷ x))) := fun x y => ((Eq.trans ((hLD (x) (y) ((y ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s8 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ (z ▷ x)))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ (z ▷ x)))).symm)).symm)
  have s10 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s14 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s2 (y)).symm)).symm) (Eq.trans (congrR (x) ((s2 (y)).symm)) (hLD (x) (y) (y))))
  have s15 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrL ((x ▷ y)) ((s2 (x)).symm)).symm) (Eq.trans (congrL ((x ▷ y)) ((s2 (x)).symm)) ((hLD (x) (x) (y)).symm))).symm)
  have s18 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ x) ▷ ((x ▷ x) ▷ y)) := fun x y => ((Eq.trans (Eq.trans (congrL (((x ▷ x) ▷ y)) (((s2 (x)).symm).symm)) ((hLD ((x ▷ x)) (x) (y)).symm)) ((s15 (x) (y)).symm)).symm)
  have s23 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ (y ▷ ((y ▷ x) ▷ y)))) := fun x y => ((Eq.trans ((congrR (x) ((s10 (x) (y) ((y ▷ x)) (y)).symm)).symm) (Eq.trans (congrL (((x ▷ y) ▷ ((x ▷ (y ▷ x)) ▷ (x ▷ y)))) (((s4 (x) (y)).symm).symm)) ((s4 ((x ▷ y)) ((x ▷ (y ▷ x)))).symm))).symm)
  have s44 : ∀ x y : α, ((x ▷ y) ▷ x) = ((x ▷ (y ▷ y)) ▷ x) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((congrL (x) ((s14 (x) (y)).symm)).symm) (Eq.trans (congrR (((x ▷ y) ▷ (x ▷ y))) (((s4 (x) (y)).symm).symm)) ((s15 ((x ▷ y)) ((x ▷ (y ▷ x)))).symm))) ((s10 (x) (y) (y) ((y ▷ x))).symm)) (s8 (x) (y) (y))).symm)
  have s60 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => (Eq.trans (((s23 (x) (y)).symm).symm) (Eq.trans (((s18 (x) ((y ▷ ((y ▷ x) ▷ y)))).symm).symm) (Eq.trans (congrR ((x ▷ x)) (congrR ((x ▷ x)) (congrR (y) (((s44 (y) (x)).symm).symm)))) ((s23 ((x ▷ x)) (y)).symm))))
  exact fun x y => (s60 (x) (y))

theorem atomic_55_3 : Implies Eq55 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ (y ▷ y))) := fun x y => ((Eq.trans ((hLD (x) (y) ((y ▷ y))).symm) ((hAx (x) (y)).symm)).symm)
  have s5 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrR (x) ((s2 (y) (x)).symm)).symm) (Eq.trans (congrR (x) (congrR ((y ▷ x)) (((hLD (y) (x) (x)).symm).symm))) ((hAx (x) ((y ▷ x))).symm))).symm)
  exact fun x y => (s5 (x) (y))

theorem atomic_56_3 : Implies Eq56 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (congrR (x) (((hAx (y) (y) (x)).symm).symm)) ((hAx (x) (y) ((y ▷ x))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_57_51 : Implies Eq57 Eq51 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_58_3 : Implies Eq58 Eq3 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (Eq.trans (congrR (x) (((hAx (y) (x) (x)).symm).symm)) (hLD (x) (y) ((x ▷ (x ▷ x))))) (congrR ((x ▷ y)) ((hAx (x) (x) (x)).symm)))
  have s11 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (Eq.trans (congrL (x) (((hAx (x) (x) (x)).symm).symm)) ((s4 (x) ((x ▷ (x ▷ x)))).symm)) ((hAx (x) (x) (x)).symm)).symm)
  have s16 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrR (x) ((s11 (y)).symm)).symm) (Eq.trans (congrR (x) (congrR (y) (((s11 (y)).symm).symm))) ((hAx (x) (y) (y)).symm))).symm)
  exact fun x y => (s16 (x) (y))

theorem atomic_59_3 : Implies Eq59 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (congrR (x) (((hAx (y) ((x ▷ x)) (x)).symm).symm)) ((hAx (x) (y) ((x ▷ x))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_60_3 : Implies Eq60 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) (x) (x)).symm).symm) (Eq.trans ((hLD (x) (y) ((x ▷ x))).symm) ((hAx (x) (y) (x) (x)).symm))).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_61_38 : Implies Eq61 Eq38 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  exact fun x y => (s6 (x) (x) (y))

theorem atomic_61_51 : Implies Eq61 Eq51 := by
  intro α _ hLD hAx
  have s5 : ∀ x y : α, x = (x ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans (((hLD (x) (y) ((x ▷ x))).symm).symm) ((hAx (x) ((x ▷ y))).symm)).symm)
  exact fun x y => (s5 (x) (y))

theorem atomic_61_64 : Implies Eq61 Eq64 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s14 : ∀ x y z : α, x = (y ▷ (x ▷ (z ▷ x))) := fun x y z => ((Eq.trans (congrR (y) (congrR (x) ((s6 (x) (x) (z)).symm))) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s14 (x) (y) (y))

theorem atomic_61_67 : Implies Eq61 Eq67 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s14 : ∀ x y z : α, x = (y ▷ (x ▷ (z ▷ x))) := fun x y z => ((Eq.trans (congrR (y) (congrR (x) ((s6 (x) (x) (z)).symm))) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s14 (x) (y) (z))

theorem atomic_61_71 : Implies Eq61 Eq71 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s13 : ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ x))) := fun x y z => ((Eq.trans (congrR (y) ((s6 (x) ((x ▷ x)) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s13 (x) (y) (y))

theorem atomic_61_74 : Implies Eq61 Eq74 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s13 : ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ x))) := fun x y z => ((Eq.trans (congrR (y) ((s6 (x) ((x ▷ x)) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  have s21 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((s13 (x) ((x ▷ x)) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s29 : ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ x))) := fun x y z w => ((Eq.trans (congrR (y) (congrR (z) ((s21 (x) (w)).symm))) ((s13 (x) (y) (z)).symm)).symm)
  exact fun x y => (s29 (x) (y) (y) (y))

theorem atomic_61_77 : Implies Eq61 Eq77 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s13 : ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ x))) := fun x y z => ((Eq.trans (congrR (y) ((s6 (x) ((x ▷ x)) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  have s21 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((s13 (x) ((x ▷ x)) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s29 : ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ x))) := fun x y z w => ((Eq.trans (congrR (y) (congrR (z) ((s21 (x) (w)).symm))) ((s13 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s29 (x) (y) (y) (z))

theorem atomic_61_81 : Implies Eq61 Eq81 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s13 : ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ x))) := fun x y z => ((Eq.trans (congrR (y) ((s6 (x) ((x ▷ x)) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y z => (s13 (x) (y) (z))

theorem atomic_61_85 : Implies Eq61 Eq85 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s13 : ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ x))) := fun x y z => ((Eq.trans (congrR (y) ((s6 (x) ((x ▷ x)) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  have s21 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((s13 (x) ((x ▷ x)) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s29 : ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ x))) := fun x y z w => ((Eq.trans (congrR (y) (congrR (z) ((s21 (x) (w)).symm))) ((s13 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s29 (x) (y) (z) (y))

theorem atomic_61_89 : Implies Eq61 Eq89 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s13 : ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ x))) := fun x y z => ((Eq.trans (congrR (y) ((s6 (x) ((x ▷ x)) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  have s21 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((s13 (x) ((x ▷ x)) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s29 : ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ x))) := fun x y z w => ((Eq.trans (congrR (y) (congrR (z) ((s21 (x) (w)).symm))) ((s13 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s29 (x) (y) (z) (z))

theorem atomic_61_93 : Implies Eq61 Eq93 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((x ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrR ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s13 : ∀ x y z : α, x = (y ▷ (z ▷ (x ▷ x))) := fun x y z => ((Eq.trans (congrR (y) ((s6 (x) ((x ▷ x)) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  have s21 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((s13 (x) ((x ▷ x)) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s29 : ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ x))) := fun x y z w => ((Eq.trans (congrR (y) (congrR (z) ((s21 (x) (w)).symm))) ((s13 (x) (y) (z)).symm)).symm)
  exact fun x y z w => (s29 (x) (y) (z) (w))

theorem atomic_62_2 : Implies Eq62 Eq2 := by
  intro α _ hLD hAx
  have s6 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (x) ((x ▷ (x ▷ x)))).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x => (s6 (x))

theorem atomic_63_1 : Implies Eq63 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ x) := fun x y => ((Eq.trans (congrR (y) (((hAx (x) (x) (x)).symm).symm)) ((hAx (x) (y) ((x ▷ x))).symm)).symm)
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) (y)).symm).symm) (Eq.trans (((s2 ((y ▷ x)) (x)).symm).symm) (Eq.trans (congrR (x) (congrR (y) (((hAx (x) (y) (x)).symm).symm))) ((hAx (y) (x) ((x ▷ (x ▷ x)))).symm))))
  exact fun x y => (s3 (x) (y))

theorem atomic_64_46 : Implies Eq64 Eq46 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_64_374 : Implies Eq64 Eq374 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ x) ▷ (y ▷ (y ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (x) ((y ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s8 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ (x ▷ z)))) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (z) (x)).symm).symm)) ((hLD (x) (y) ((z ▷ (x ▷ z)))).symm)).symm)
  have s10 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s23 : ∀ x y : α, (x ▷ (x ▷ y)) = (y ▷ ((x ▷ y) ▷ y)) := fun x y => ((Eq.trans ((congrR (y) (s8 (x) (y) (y))).symm) (Eq.trans ((congrR (y) ((s10 (x) (y) (y) ((x ▷ y))).symm)).symm) (Eq.trans (congrL (((x ▷ y) ▷ ((x ▷ y) ▷ (x ▷ (x ▷ y))))) (((s3 (y) (x)).symm).symm)) ((s3 ((x ▷ (x ▷ y))) ((x ▷ y))).symm)))).symm)
  have s34 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => (Eq.trans (Eq.trans (((s3 ((x ▷ y)) (y)).symm).symm) (Eq.trans (congrR ((y ▷ (x ▷ y))) (congrL ((y ▷ (x ▷ y))) (((hAx (y) (x)).symm).symm))) ((s23 (x) ((y ▷ (x ▷ y)))).symm))) (s8 (x) (x) (y)))
  exact fun x y => (s34 (x) (y))

theorem atomic_65_13 : Implies Eq65 Eq13 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, x = (y ▷ ((x ▷ y) ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrR (y) ((hLD (x) (y) (y)).symm)) ((hAx (x) (y)).symm)).symm)
  have s5 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((s4 (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (x) (((x ▷ x) ▷ (x ▷ x)))).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  have s15 : ∀ x y : α, x = (y ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrR (y) (congrR (x) (((s5 (y)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s15 (x) (y))

theorem atomic_66_1 : Implies Eq66 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ y) := fun x y => ((Eq.trans (congrR (y) (((hAx (y) (x) (x)).symm).symm)) ((hAx (x) (y) ((x ▷ x))).symm)).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (x ▷ z)) := fun x y z => ((Eq.trans (congrR (y) (congrR (x) (((hAx (z) (y) (x)).symm).symm))) ((hAx (x) (y) ((z ▷ (y ▷ x)))).symm)).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s3 (x) (x) (x)).symm).symm) (Eq.trans (congrR (x) ((s2 ((y ▷ (x ▷ x))) (x)).symm)) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s4 (x) (y))

theorem atomic_67_61 : Implies Eq67 Eq61 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

end

end SelfDistributive.AtomicEdges
