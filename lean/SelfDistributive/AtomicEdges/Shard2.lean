module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.HardEdges
public import SelfDistributive.FiniteZeropotent

/-! # Atomic Chiral LD Implication Proofs — Shard 2 (214 theorems) -/

namespace SelfDistributive.AtomicEdges

open SelfDistributive SelfDistributive.Equations

@[expose] public section

theorem atomic_68_1 : Implies Eq68 Eq1 := by
  intro α _ hLD hAx
  have s5 : ∀ x y : α, x = (x ▷ y) := fun x y => (Eq.trans (Eq.trans (((hAx (x) ((x ▷ x)) (y)).symm).symm) ((hLD (x) (x) ((y ▷ (x ▷ x)))).symm)) (congrR (x) ((hAx (y) (x) (x)).symm)))
  have s6 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (((s5 (x) ((y ▷ x))).symm).symm) (Eq.trans (congrL ((y ▷ x)) (((hAx (x) (y) (x)).symm).symm)) ((hLD (y) ((x ▷ (x ▷ y))) (x)).symm))) ((s5 (y) (((x ▷ (x ▷ y)) ▷ x))).symm))
  exact fun x y => (s6 (x) (y))

theorem atomic_69_1 : Implies Eq69 Eq1 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans ((hLD (x) (y) ((x ▷ x))).symm) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s4 (x) (y))

theorem atomic_70_1 : Implies Eq70 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) ((y ▷ (x ▷ x))) ((x ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hAx ((y ▷ (x ▷ x))) (x) (x) (x)).symm)) ((hAx (y) (x) (x) (x)).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_71_54 : Implies Eq71 Eq54 := by
  intro α _ hLD hAx
  have s5 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ (y ▷ x))) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((hLD (x) (y) (x)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s23 : ∀ x y : α, x = (x ▷ (y ▷ (y ▷ x))) := fun x y => (Eq.trans (((s5 (x) (y)).symm).symm) ((hLD (x) (y) ((y ▷ x))).symm))
  exact fun x y => (s23 (x) (y))

theorem atomic_72_2 : Implies Eq72 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ y) ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans ((hLD (y) (y) ((x ▷ y))).symm) ((hAx (x) (y)).symm)).symm)
  have s12 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((s2 (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s17 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrR (x) (congrR (x) (((s12 (x)).symm).symm))) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s22 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s17 (x)).symm).symm) (Eq.trans (congrR (x) (((s17 (x)).symm).symm)) ((hAx (x) (x)).symm))).symm)
  exact fun x => (s22 (x))

theorem atomic_72_124 : Implies Eq72 Eq124 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ y) ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans ((hLD (y) (y) ((x ▷ y))).symm) ((hAx (x) (y)).symm)).symm)
  have s12 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((s2 (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s17 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrR (x) (congrR (x) (((s12 (x)).symm).symm))) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s22 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s17 (x)).symm).symm) (Eq.trans (congrR (x) (((s17 (x)).symm).symm)) ((hAx (x) (x)).symm))).symm)
  have s24 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s22 (x)).symm)).symm) (Eq.trans ((congrR ((x ▷ y)) ((s17 (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s17 (x)).symm)) ((hLD (x) (y) (x)).symm)))).symm)
  have s25 : ∀ x y : α, x = (y ▷ ((y ▷ x) ▷ y)) := fun x y => ((Eq.trans (congrR (y) ((s24 (y) (x)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s25 (x) (y))

theorem atomic_72_228 : Implies Eq72 Eq228 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ y) ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans ((hLD (y) (y) ((x ▷ y))).symm) ((hAx (x) (y)).symm)).symm)
  have s12 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((s2 (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm)).symm)
  have s17 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrR (x) (congrR (x) (((s12 (x)).symm).symm))) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s22 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s17 (x)).symm).symm) (Eq.trans (congrR (x) (((s17 (x)).symm).symm)) ((hAx (x) (x)).symm))).symm)
  have s24 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s22 (x)).symm)).symm) (Eq.trans ((congrR ((x ▷ y)) ((s17 (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s17 (x)).symm)) ((hLD (x) (y) (x)).symm)))).symm)
  have s38 : ∀ x y : α, x = ((y ▷ (y ▷ x)) ▷ y) := fun x y => (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (congrR (y) (((s24 (y) (x)).symm).symm)) (s24 (y) ((y ▷ x)))))
  exact fun x y => (s38 (x) (y))

theorem atomic_73_1 : Implies Eq73 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (congrR (x) (((hAx (y) (x) (x)).symm).symm)) ((hAx (x) (x) ((y ▷ x))).symm)).symm)
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) ((x ▷ x))).symm).symm) (Eq.trans (congrR (x) (congrR (x) (((hAx (x) (y) (x)).symm).symm))) ((hAx (y) (x) ((y ▷ (x ▷ x)))).symm)))
  exact fun x y => (s3 (x) (y))

theorem atomic_74_46 : Implies Eq74 Eq46 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_74_374 : Implies Eq74 Eq374 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ y) ▷ (y ▷ (y ▷ x))) := fun x y => ((Eq.trans ((hLD (y) (y) ((y ▷ x))).symm) ((hAx (x) (y)).symm)).symm)
  have s13 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((hAx (y) (x)).symm).symm)) ((s2 ((x ▷ y)) (x)).symm)).symm)
  exact fun x y => (s13 (x) (y))

theorem atomic_75_1 : Implies Eq75 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_76_1 : Implies Eq76 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_77_61 : Implies Eq77 Eq61 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (congrR (x) (((hAx (y) (x) (z)).symm).symm)) ((hAx ((z ▷ y)) (x) (x)).symm))
  have s3 : ∀ x y z : α, x = ((y ▷ y) ▷ (y ▷ (z ▷ x))) := fun x y z => (Eq.trans (((hAx (x) (y) (z)).symm).symm) (hLD (y) (y) ((z ▷ x))))
  have s14 : ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ x))) := fun x y z w => (Eq.trans (((s3 (x) (z) (w)).symm).symm) ((s2 (y) ((z ▷ (w ▷ x))) ((z ▷ z))).symm))
  exact fun x y => (s14 (x) (y) (x) (x))

theorem atomic_78_1 : Implies Eq78 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_79_1 : Implies Eq79 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_80_1 : Implies Eq80 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_81_61 : Implies Eq81 Eq61 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_82_1 : Implies Eq82 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (y)).symm).symm) (Eq.trans (congrR (x) (((hLD (y) (x) (x)).symm).symm)) ((hAx (y) (x) ((y ▷ x))).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_83_1 : Implies Eq83 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans (congrR (y) (((hAx (z) ((z ▷ x)) (x)).symm).symm)) ((hAx (x) (y) ((z ▷ x))).symm)).symm)
  have s5 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) (x) ((x ▷ (y ▷ x)))).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s5 (x) (y))

theorem atomic_84_1 : Implies Eq84 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (((x ▷ (y ▷ x)) ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hAx ((x ▷ (y ▷ x))) (x) (x) (x)).symm)) ((hAx (y) (x) (x) (x)).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_85_61 : Implies Eq85 Eq61 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ (y ▷ (z ▷ x))) := fun x y z => ((Eq.trans (congrR (y) (((hLD (y) (z) (x)).symm).symm)) ((hAx (x) (y) ((y ▷ z))).symm)).symm)
  have s11 : ∀ x y z : α, x = ((y ▷ y) ▷ (y ▷ (z ▷ x))) := fun x y z => (Eq.trans (((s2 (x) (y) (z)).symm).symm) (hLD (y) (y) ((z ▷ x))))
  have s14 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((s2 ((x ▷ y)) (x) (z)).symm).symm) (Eq.trans (congrR (x) (congrR (x) (((hLD (z) (x) (y)).symm).symm))) ((s2 ((z ▷ y)) (x) ((z ▷ x))).symm)))
  have s19 : ∀ x y z w : α, x = (y ▷ (z ▷ (w ▷ x))) := fun x y z w => (Eq.trans (((s11 (x) (z) (w)).symm).symm) ((s14 (y) ((z ▷ (w ▷ x))) ((z ▷ z))).symm))
  exact fun x y => (s19 (x) (y) (x) (x))

theorem atomic_86_1 : Implies Eq86 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_87_1 : Implies Eq87 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_88_1 : Implies Eq88 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_89_61 : Implies Eq89 Eq61 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_90_1 : Implies Eq90 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_91_1 : Implies Eq91 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_92_1 : Implies Eq92 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_93_61 : Implies Eq93 Eq61 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x) (x))

theorem atomic_94_1 : Implies Eq94 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_95_1 : Implies Eq95 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_96_1 : Implies Eq96 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_97_1 : Implies Eq97 Eq1 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans (hAx (x) (x) (x) (x) (x)) ((hAx (y) (x) (x) (x) (x)).symm))

theorem atomic_98_7 : Implies Eq98 Eq7 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = ((x ▷ (x ▷ x)) ▷ (x ▷ x)) := fun x => ((Eq.trans ((hLD (x) ((x ▷ x)) (x)).symm) ((hAx (x)).symm)).symm)
  have s4 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ (((x ▷ x) ▷ x) ▷ y)) := fun x y => (Eq.trans (congrL ((x ▷ y)) (((hAx (x)).symm).symm)) ((hLD (x) (((x ▷ x) ▷ x)) (y)).symm))
  have s12 : ∀ x : α, x = (((x ▷ x) ▷ (x ▷ x)) ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) ((hLD (x) (x) (x)).symm)) ((s2 (x)).symm)).symm)
  have s13 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((s12 (x)).symm).symm)) ((hAx ((x ▷ x))).symm)).symm)
  have s14 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((s4 (x) (x)).symm).symm) (Eq.trans (congrR (x) (congrL (x) ((s13 (x)).symm))) ((hAx (x)).symm))).symm)
  exact fun x => (s14 (x))

theorem atomic_99_8 : Implies Eq99 Eq8 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrR (x) (((hAx ((x ▷ x)) (x)).symm).symm)) ((hAx (x) ((((x ▷ x) ▷ (x ▷ x)) ▷ x))).symm)).symm)
  have s3 : ∀ x y : α, x = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrL ((x ▷ y)) ((s2 (x)).symm)).symm) (Eq.trans ((hLD (x) ((x ▷ x)) (y)).symm) ((hAx (x) (y)).symm))).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_100_7 : Implies Eq100 Eq7 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrR (x) (congrL (x) (((hAx (x) (x)).symm).symm))) ((hAx (x) (((x ▷ x) ▷ x))).symm)).symm)
  exact fun x => (s2 (x))

theorem atomic_101_2 : Implies Eq101 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrR (x) (congrL (((x ▷ x) ▷ x)) (((hAx (x) (x)).symm).symm))) ((hAx (x) (((x ▷ x) ▷ x))).symm))).symm)
  exact fun x => (s2 (x))

theorem atomic_102_8 : Implies Eq102 Eq8 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrR (x) (((hAx ((x ▷ y)) (x) (x)).symm).symm)) ((hAx (x) (y) ((((x ▷ y) ▷ x) ▷ x))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_103_7 : Implies Eq103 Eq7 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((hLD (x) ((y ▷ x)) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s14 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((s3 (x) ((x ▷ x))).symm)).symm)
  exact fun x => (s14 (x))

theorem atomic_104_52 : Implies Eq104 Eq52 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((hLD (x) ((y ▷ x)) (y)).symm) ((hAx (x) (y)).symm)).symm)
  have s12 : ∀ x : α, x = (x ▷ (x ▷ (x ▷ x))) := fun x => ((Eq.trans (congrL ((x ▷ (x ▷ x))) (((hAx (x) (x)).symm).symm)) ((s3 (x) ((x ▷ x))).symm)).symm)
  have s17 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => (Eq.trans (((s3 (x) (x)).symm).symm) (Eq.trans (congrR ((x ▷ (x ▷ x))) (congrL (x) (((s12 (x)).symm).symm))) ((hAx ((x ▷ (x ▷ x))) (x)).symm)))
  have s20 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (Eq.trans (congrR ((x ▷ y)) (((s12 (x)).symm).symm)) ((hLD (x) (y) ((x ▷ (x ▷ x)))).symm)) (congrR (x) (congrR (y) ((s17 (x)).symm)))).symm)
  have s25 : ∀ x y : α, x = (x ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrR (x) (((s20 (y) (x)).symm).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s25 (x) (y))

theorem atomic_105_3 : Implies Eq105 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (x) (((hAx ((y ▷ x)) (x) (x)).symm).symm)) ((hAx (x) (y) (((x ▷ (y ▷ x)) ▷ x))).symm)).symm)
  have s3 : ∀ x y z : α, x = (x ▷ (y ▷ (x ▷ z))) := fun x y z => ((Eq.trans (congrR (x) (((hLD (y) (x) (z)).symm).symm)) ((hAx (x) (y) ((y ▷ z))).symm)).symm)
  have s14 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (Eq.trans (((s2 ((x ▷ y)) (x)).symm).symm) ((hLD (x) (y) ((x ▷ y))).symm)) ((s3 (x) (y) (y)).symm)).symm)
  exact fun x y => (s14 (x) (y))

theorem atomic_106_9 : Implies Eq106 Eq9 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((x ▷ (y ▷ y)) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((hLD (x) ((y ▷ y)) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s5 : ∀ x y z : α, x = (x ▷ ((y ▷ (z ▷ z)) ▷ x)) := fun x y z => ((Eq.trans (congrR (x) (congrL (x) (((hLD (y) (z) (z)).symm).symm))) ((hAx (x) ((y ▷ z))).symm)).symm)
  have s21 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (x) (congrL (x) (((s3 (y) (x)).symm).symm))) ((s5 (x) ((y ▷ (x ▷ x))) (y)).symm)).symm)
  exact fun x y => (s21 (x) (y))

theorem atomic_107_3 : Implies Eq107 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((x ▷ (y ▷ y)) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((hLD (x) ((y ▷ y)) (y)).symm) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrR (x) ((s2 (y) (x)).symm)).symm) (Eq.trans (congrR (x) (congrL ((y ▷ x)) (((hLD (y) (x) (x)).symm).symm))) ((hAx (x) ((y ▷ x))).symm))).symm)
  exact fun x y => (s4 (x) (y))

theorem atomic_108_3 : Implies Eq108 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (congrR (x) (((hAx ((y ▷ y)) (x) (x)).symm).symm)) ((hAx (x) (y) (((x ▷ x) ▷ x))).symm)).symm)
  have s12 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrR (x) ((s2 (y) (x)).symm)).symm) (Eq.trans (congrR (x) (((hLD (y) (x) (x)).symm).symm)) ((s2 (x) ((y ▷ x))).symm))).symm)
  exact fun x y => (s12 (x) (y))

theorem atomic_109_9 : Implies Eq109 Eq9 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (x) (congrL (x) (((hAx (y) (x) (x)).symm).symm))) ((hAx (x) (y) (((x ▷ x) ▷ y))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_110_3 : Implies Eq110 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (congrR (x) (congrL (y) (((hAx (y) (x) (x)).symm).symm))) ((hAx (x) (y) (((x ▷ x) ▷ x))).symm)).symm)
  have s5 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (Eq.trans (congrR (x) (((hAx (y) (x) (x)).symm).symm)) (hLD (x) (y) (((x ▷ x) ▷ x)))) (congrR ((x ▷ y)) ((hAx (x) (x) (x)).symm)))
  have s10 : ∀ x y z : α, x = (x ▷ ((y ▷ y) ▷ z)) := fun x y z => ((Eq.trans (congrR (x) (((s2 (((y ▷ y) ▷ z)) (y)).symm).symm)) ((hAx (x) ((y ▷ y)) (z)).symm)).symm)
  have s13 : ∀ x y : α, x = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (congrL ((x ▷ y)) (((s2 (x) (x)).symm).symm)) ((hLD (x) ((x ▷ x)) (y)).symm)) ((s10 (x) (x) (y)).symm)).symm)
  have s14 : ∀ x y z : α, x = (x ▷ (y ▷ z)) := fun x y z => ((Eq.trans ((congrR (x) ((s13 ((y ▷ z)) (z)).symm)).symm) (Eq.trans ((congrR (x) (congrL (((y ▷ z) ▷ z)) ((s5 (y) (z)).symm))).symm) (Eq.trans (congrR (x) ((hLD ((y ▷ z)) (y) (z)).symm)) ((s2 (x) ((y ▷ z))).symm)))).symm)
  have s15 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (congrR (x) (((hAx (y) (x) (x)).symm).symm)) ((s14 (x) (y) (((x ▷ x) ▷ x))).symm)).symm)
  exact fun x y => (s15 (x) (y))

theorem atomic_111_3 : Implies Eq111 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrR (x) ((hAx (y) (x) (x)).symm)).symm) (Eq.trans (congrR (x) (((hAx ((y ▷ ((x ▷ x) ▷ x))) (x) (x)).symm).symm)) ((hAx (x) (y) (((x ▷ x) ▷ x))).symm))).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_112_3 : Implies Eq112 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, x = ((x ▷ y) ▷ (x ▷ (z ▷ w))) := fun x y z w => (Eq.trans (((hAx (x) (y) (z) ((y ▷ w))).symm).symm) (Eq.trans (congrR (x) ((hLD (y) (z) (w)).symm)) (hLD (x) (y) ((z ▷ w)))))
  have s3 : ∀ x y z w : α, (x ▷ y) = (x ▷ (y ▷ (z ▷ w))) := fun x y z w => (Eq.trans (((hAx ((x ▷ y)) (x) (z) ((x ▷ w))).symm).symm) (Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)))
  have s4 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (Eq.trans (((s3 (x) (y) (x) (x)).symm).symm) (Eq.trans (congrR (x) (((hLD (y) (x) (x)).symm).symm)) (hLD (x) ((y ▷ x)) ((y ▷ x))))) ((s2 (x) ((y ▷ x)) (y) (x)).symm)).symm)
  exact fun x y => (s4 (x) (y))

theorem atomic_113_12 : Implies Eq113 Eq12 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ (x ▷ x)) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) ((x ▷ x)) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s5 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans ((congrR (x) ((s3 (y) (z)).symm)).symm) (Eq.trans (congrR (x) (congrL ((z ▷ y)) (((hLD (z) (y) (y)).symm).symm))) ((hAx ((z ▷ y)) (x)).symm)))
  have s12 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) ((s5 ((x ▷ x)) (x) (z)).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s12 (x) (y) (x))

theorem atomic_114_13 : Implies Eq114 Eq13 := by
  intro α _ hLD hAx
  have s4 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans ((congrR ((x ▷ x)) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD ((x ▷ x)) (x) (((x ▷ x) ▷ x))).symm).symm) ((hAx (x) (((x ▷ x) ▷ x))).symm))).symm)
  have s12 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s14 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrR (x) (((s4 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  have s16 : ∀ x y : α, x = (y ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrR (y) (congrR (x) ((s14 (y)).symm))).symm) (Eq.trans ((congrR (y) (congrL ((y ▷ y)) ((s14 (x)).symm))).symm) (Eq.trans (((s12 (y) ((x ▷ x)) (y) (y)).symm).symm) (Eq.trans ((s14 ((y ▷ ((x ▷ x) ▷ y)))).symm) ((hAx (x) (y)).symm))))).symm)
  exact fun x y => (s16 (x) (y))

theorem atomic_115_1 : Implies Eq115 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans (congrR (y) (((hAx (z) ((x ▷ x)) (x)).symm).symm)) ((hAx (x) (y) (((z ▷ z) ▷ x))).symm)).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) (x) (((y ▷ y) ▷ x))).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_116_7 : Implies Eq116 Eq7 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (((y ▷ x) ▷ y) ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (((y ▷ x) ▷ y)) (congrL (x) (((hAx (y) (x)).symm).symm))) ((hAx (x) (((y ▷ x) ▷ y))).symm)).symm)
  have s3 : ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) ((x ▷ y)) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s10 : ∀ x y z w : α, ((x ▷ y) ▷ (z ▷ (x ▷ w))) = (((x ▷ y) ▷ z) ▷ (x ▷ (y ▷ w))) := fun x y z w => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hLD (x) (y) (w)).symm).symm)) ((hLD ((x ▷ y)) (z) ((x ▷ w))).symm)).symm)
  have s13 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (y ▷ (x ▷ (y ▷ x)))) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (congrL ((x ▷ (y ▷ x))) (((s3 (y) (x)).symm).symm))) ((hAx ((x ▷ (y ▷ x))) ((x ▷ y))).symm)).symm)
  have s14 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ (x ▷ x))) := fun x => ((Eq.trans (congrL ((x ▷ (x ▷ x))) (((hAx (x) (x)).symm).symm)) ((s3 ((x ▷ x)) (x)).symm)).symm)
  have s24 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((s13 (x) (x)).symm).symm) (Eq.trans (((s10 (x) (x) (x) ((x ▷ x))).symm).symm) (Eq.trans (congrR (((x ▷ x) ▷ x)) ((s14 (x)).symm)) ((s2 (x) (x)).symm)))).symm)
  exact fun x => (s24 (x))

theorem atomic_116_374 : Implies Eq116 Eq374 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) ((x ▷ y)) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ (y ▷ ((z ▷ x) ▷ z))) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((hAx (z) (x)).symm).symm)) ((hLD (x) (y) (((z ▷ x) ▷ z))).symm)).symm)
  have s8 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s14 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ (x ▷ x))) := fun x => ((Eq.trans (congrL ((x ▷ (x ▷ x))) (((hAx (x) (x)).symm).symm)) ((s3 ((x ▷ x)) (x)).symm)).symm)
  have s20 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s14 (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s14 (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s32 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans ((s6 (x) (x) (y)).symm) (Eq.trans (((s8 (x) (x) ((y ▷ x)) (y)).symm).symm) (Eq.trans (congrR ((x ▷ x)) (congrL ((x ▷ y)) (((s20 (x) (y)).symm).symm))) ((hAx ((x ▷ y)) ((x ▷ x))).symm)))).symm)
  exact fun x y => (s32 (x) (y))

theorem atomic_117_2 : Implies Eq117 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ (y ▷ y)) := fun x y => ((Eq.trans ((hLD (y) ((x ▷ y)) (y)).symm) ((hAx (x) (y)).symm)).symm)
  have s8 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s17 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((s2 (x) (x)).symm)).symm) (Eq.trans (((s8 (x) ((x ▷ (x ▷ x))) (x) (x)).symm).symm) (Eq.trans (congrL (((x ▷ x) ▷ (x ▷ x))) (((hLD (x) (x) ((x ▷ x))).symm).symm)) ((s2 (x) ((x ▷ x))).symm)))).symm)
  exact fun x => (s17 (x))

theorem atomic_117_221 : Implies Eq117 Eq221 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ (y ▷ y)) := fun x y => ((Eq.trans ((hLD (y) ((x ▷ y)) (y)).symm) ((hAx (x) (y)).symm)).symm)
  have s8 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s9 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s13 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (congrL ((y ▷ y)) (((hAx (x) (y)).symm).symm)) ((s2 ((x ▷ y)) (y)).symm)).symm)
  have s17 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((s2 (x) (x)).symm)).symm) (Eq.trans (((s8 (x) ((x ▷ (x ▷ x))) (x) (x)).symm).symm) (Eq.trans (congrL (((x ▷ x) ▷ (x ▷ x))) (((hLD (x) (x) ((x ▷ x))).symm).symm)) ((s2 (x) ((x ▷ x))).symm)))).symm)
  have s20 : ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ y) := fun x y => ((Eq.trans ((congrL (y) (congrR (y) ((s13 (x) (y)).symm))).symm) (Eq.trans ((congrL (y) ((s9 (y) (x) (y) (y)).symm)).symm) (Eq.trans (((s13 (((y ▷ (x ▷ y)) ▷ (y ▷ (x ▷ y)))) (y)).symm).symm) (Eq.trans (congrL ((y ▷ y)) ((s17 ((y ▷ (x ▷ y)))).symm)) ((s2 (x) (y)).symm))))).symm)
  exact fun x y => (s20 (x) (y))

theorem atomic_117_273 : Implies Eq117 Eq273 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ (x ▷ y)) ▷ (y ▷ y)) := fun x y => ((Eq.trans ((hLD (y) ((x ▷ y)) (y)).symm) ((hAx (x) (y)).symm)).symm)
  have s13 : ∀ x y : α, (x ▷ y) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (congrL ((y ▷ y)) (((hAx (x) (y)).symm).symm)) ((s2 ((x ▷ y)) (y)).symm)).symm)
  have s16 : ∀ x y : α, x = (((y ▷ x) ▷ y) ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((s13 ((y ▷ x)) (y)).symm)).symm) (Eq.trans (((s13 (((y ▷ x) ▷ (y ▷ y))) (y)).symm).symm) (Eq.trans (congrL ((y ▷ y)) ((hLD (y) (x) (y)).symm)) ((s2 (x) (y)).symm)))).symm)
  exact fun x y => (s16 (x) (y))

theorem atomic_118_1 : Implies Eq118 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans (congrR (y) (((hAx (z) ((x ▷ y)) (x)).symm).symm)) ((hAx (x) (y) (((z ▷ (x ▷ y)) ▷ x))).symm)).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) (x) (((y ▷ x) ▷ x))).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_119_12 : Implies Eq119 Eq12 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) (congrL (x) (((hAx (z) (x) (x)).symm).symm))) ((hAx (x) (y) (((z ▷ x) ▷ z))).symm)).symm)
  exact fun x y => (s3 (x) (y) (x))

theorem atomic_120_1 : Implies Eq120 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) ((x ▷ x))).symm).symm) (Eq.trans (congrR (x) (congrL (x) ((hLD (x) (y) (x)).symm))) ((hAx (x) (x) ((y ▷ x))).symm))).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (Eq.trans (((hAx (x) (y) (x)).symm).symm) (hLD (y) ((x ▷ x)) (y))) ((s3 ((y ▷ (x ▷ x))) ((y ▷ y))).symm)) ((s3 (y) ((x ▷ x))).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_121_1 : Implies Eq121 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans (congrR (y) (((hAx (z) ((x ▷ ((z ▷ x) ▷ x))) (x)).symm).symm)) ((hAx (x) (y) (((z ▷ x) ▷ x))).symm)).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) (x) (((y ▷ x) ▷ x))).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_122_1 : Implies Eq122 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) ((x ▷ x)) (x)).symm).symm) (Eq.trans (congrR (x) (congrL (x) ((hLD (x) (y) (x)).symm))) ((hAx (x) (x) ((y ▷ x)) (x)).symm))).symm)
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) ((y ▷ (x ▷ x)))).symm).symm) (Eq.trans (congrR (x) (((hLD (y) (x) (x)).symm).symm)) ((hAx (y) (x) (x) ((y ▷ x))).symm)))
  exact fun x y => (s3 (x) (y))

theorem atomic_123_7 : Implies Eq123 Eq7 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ (y ▷ x)) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) ((y ▷ x)) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s11 : ∀ x y : α, (x ▷ y) = ((x ▷ (x ▷ y)) ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrR ((x ▷ (x ▷ y))) (congrL ((x ▷ y)) (((s3 (y) (x)).symm).symm))) ((hAx ((x ▷ y)) ((x ▷ (x ▷ y)))).symm)).symm)
  have s16 : ∀ x : α, (x ▷ x) = (x ▷ ((x ▷ x) ▷ (x ▷ x))) := fun x => (Eq.trans (((s11 (x) (x)).symm).symm) ((hLD (x) ((x ▷ x)) ((x ▷ x))).symm))
  have s18 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s16 (y)).symm)).symm) (Eq.trans (congrR (x) ((s16 (y)).symm)) (hLD (x) (y) (y))))
  have s26 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => (Eq.trans (Eq.trans (((s3 (x) (x)).symm).symm) (Eq.trans ((congrR ((x ▷ (x ▷ x))) ((s16 (x)).symm)).symm) (Eq.trans (congrL ((x ▷ ((x ▷ x) ▷ (x ▷ x)))) (congrR (x) (((s16 (x)).symm).symm))) ((s3 (((x ▷ x) ▷ (x ▷ x))) (x)).symm)))) ((s18 (x) (x)).symm))
  exact fun x => (s26 (x))

theorem atomic_123_374 : Implies Eq123 Eq374 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = ((y ▷ (y ▷ x)) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) ((y ▷ x)) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s8 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ y) ▷ ((x ▷ z) ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ y)) ((hLD (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ w))).symm)).symm)
  have s11 : ∀ x y : α, (x ▷ y) = ((x ▷ (x ▷ y)) ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrR ((x ▷ (x ▷ y))) (congrL ((x ▷ y)) (((s3 (y) (x)).symm).symm))) ((hAx ((x ▷ y)) ((x ▷ (x ▷ y)))).symm)).symm)
  have s16 : ∀ x : α, (x ▷ x) = (x ▷ ((x ▷ x) ▷ (x ▷ x))) := fun x => (Eq.trans (((s11 (x) (x)).symm).symm) ((hLD (x) ((x ▷ x)) ((x ▷ x))).symm))
  have s18 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s16 (y)).symm)).symm) (Eq.trans (congrR (x) ((s16 (y)).symm)) (hLD (x) (y) (y))))
  have s20 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s16 (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s16 (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s26 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => (Eq.trans (Eq.trans (((s3 (x) (x)).symm).symm) (Eq.trans ((congrR ((x ▷ (x ▷ x))) ((s16 (x)).symm)).symm) (Eq.trans (congrL ((x ▷ ((x ▷ x) ▷ (x ▷ x)))) (congrR (x) (((s16 (x)).symm).symm))) ((s3 (((x ▷ x) ▷ (x ▷ x))) (x)).symm)))) ((s18 (x) (x)).symm))
  have s37 : ∀ x y : α, (x ▷ x) = (y ▷ ((y ▷ x) ▷ (x ▷ x))) := fun x y => (Eq.trans (Eq.trans ((congrR (x) ((s3 (x) (y)).symm)).symm) (Eq.trans (congrL (((y ▷ (y ▷ x)) ▷ (y ▷ x))) (((s3 (x) (y)).symm).symm)) ((s18 ((y ▷ (y ▷ x))) ((y ▷ x))).symm))) ((s8 (y) ((y ▷ x)) (x) (x)).symm))
  have s49 : ∀ x y : α, x = (y ▷ ((y ▷ (x ▷ x)) ▷ x)) := fun x y => ((Eq.trans (Eq.trans (Eq.trans ((congrR (y) (congrR ((y ▷ (x ▷ x))) ((s26 (x)).symm))).symm) (Eq.trans (congrR (y) (congrR ((y ▷ (x ▷ x))) (((s20 (x) (x)).symm).symm))) ((s37 ((x ▷ x)) (y)).symm))) ((s18 (x) (x)).symm)) ((s26 (x)).symm)).symm)
  have s54 : ∀ x y z : α, (x ▷ (y ▷ ((x ▷ (z ▷ z)) ▷ z))) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((s49 (z) (x)).symm).symm)) ((hLD (x) (y) (((x ▷ (z ▷ z)) ▷ z))).symm)).symm)
  have s55 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans ((s54 (x) (x) (y)).symm) (Eq.trans ((congrR (x) (congrR (x) (congrL (y) ((s18 (x) (y)).symm)))).symm) (Eq.trans (congrR (x) (((hLD (x) (((x ▷ y) ▷ (x ▷ y))) (y)).symm).symm)) ((s49 ((x ▷ y)) (x)).symm)))).symm)
  exact fun x y => (s55 (x) (y))

theorem atomic_124_72 : Implies Eq124 Eq72 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (congrR (x) (congrL (x) (((hAx (y) (x)).symm).symm))) ((hAx (((x ▷ y) ▷ x)) (x)).symm))
  have s14 : ∀ x y : α, x = (y ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrR (y) (((s2 (y) (x)).symm).symm)) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s14 (x) (y))

theorem atomic_125_1 : Implies Eq125 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans (congrR (y) (((hAx (z) ((y ▷ x)) (x)).symm).symm)) ((hAx (x) (y) ((((y ▷ x) ▷ z) ▷ x))).symm)).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) (x) (((x ▷ y) ▷ x))).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_126_15 : Implies Eq126 Eq15 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = (((x ▷ x) ▷ (x ▷ x)) ▷ y) := fun x y => (Eq.trans (congrR (x) (((hAx (y) ((x ▷ x))).symm).symm)) ((hAx ((((x ▷ x) ▷ (x ▷ x)) ▷ y)) (x)).symm))
  have s3 : ∀ x y : α, x = ((y ▷ (y ▷ y)) ▷ (y ▷ x)) := fun x y => ((Eq.trans ((hLD (y) ((y ▷ y)) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s18 : ∀ x y : α, x = (y ▷ (y ▷ x)) := fun x y => ((Eq.trans (((s2 (y) ((y ▷ x))).symm).symm) (Eq.trans (congrL ((y ▷ x)) ((hLD (y) (y) (y)).symm)) ((s3 (x) (y)).symm))).symm)
  exact fun x y => (s18 (x) (y))

theorem atomic_127_1 : Implies Eq127 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_128_1 : Implies Eq128 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_129_12 : Implies Eq129 Eq12 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) (congrL (x) (((hAx (z) (y) (x)).symm).symm))) ((hAx (x) (y) (((y ▷ x) ▷ z))).symm)).symm)
  exact fun x y => (s2 (x) (y) (x))

theorem atomic_130_1 : Implies Eq130 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_131_1 : Implies Eq131 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_132_1 : Implies Eq132 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_133_12 : Implies Eq133 Eq12 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = ((z ▷ y) ▷ y) := fun x y z => (Eq.trans (congrR (x) (((hAx (y) ((x ▷ ((z ▷ y) ▷ y))) (z)).symm).symm)) ((hAx (((z ▷ y) ▷ y)) (x) (x)).symm))
  have s9 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) (((s2 (z) (x) (x)).symm).symm)) ((hAx (x) (y) (x)).symm)).symm)
  exact fun x y => (s9 (x) (y) (x))

theorem atomic_134_1 : Implies Eq134 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx ((x ▷ y)) (x) (z)).symm).symm) (Eq.trans (congrR (x) (congrL (x) (((hLD (z) (x) (y)).symm).symm))) ((hAx ((z ▷ y)) (x) ((z ▷ x))).symm)))
  have s5 : ∀ x y : α, x = ((y ▷ x) ▷ x) := fun x y => (Eq.trans (Eq.trans (((hAx (x) (((y ▷ x) ▷ x)) (y)).symm).symm) ((hLD ((y ▷ x)) (x) (((y ▷ x) ▷ x))).symm)) (congrR ((y ▷ x)) ((hAx (x) (x) (y)).symm)))
  have s9 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s13 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrR (x) (((s5 (x) (x)).symm).symm)) ((hAx (x) (x) (x)).symm)).symm)
  have s20 : ∀ x y : α, x = (y ▷ x) := fun x y => (Eq.trans (((s5 (x) (x)).symm).symm) (s2 ((x ▷ x)) (x) (y)))
  have s21 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s13 (x)).symm).symm) (Eq.trans (((s20 ((x ▷ x)) ((x ▷ y))).symm).symm) (Eq.trans (((s20 (((x ▷ y) ▷ (x ▷ x))) (x)).symm).symm) (Eq.trans (((s9 (x) ((x ▷ y)) (x) (x)).symm).symm) (Eq.trans ((s13 ((x ▷ ((x ▷ y) ▷ x)))).symm) ((hAx (y) (x) (x)).symm))))))
  exact fun x y => (s21 (x) (y))

theorem atomic_135_1 : Implies Eq135 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans (congrR (y) (((hAx (z) ((((x ▷ z) ▷ x) ▷ x)) (x)).symm).symm)) ((hAx (x) (y) (((x ▷ z) ▷ x))).symm)).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) (x) (((x ▷ y) ▷ x))).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_136_1 : Implies Eq136 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) ((x ▷ y)) (((x ▷ y) ▷ x))).symm).symm) (Eq.trans (congrR (x) ((hLD ((x ▷ y)) (x) (x)).symm)) ((hAx (y) (x) (x) ((x ▷ x))).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_137_15 : Implies Eq137 Eq15 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z w : α, (x ▷ y) = ((x ▷ z) ▷ (x ▷ ((w ▷ z) ▷ y))) := fun x y z w => (Eq.trans (congrR (x) (((hAx (y) (z) (w)).symm).symm)) (hLD (x) (z) (((w ▷ z) ▷ y))))
  have s10 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((hAx (y) (x) (x)).symm).symm)) ((s3 (x) (y) (x) (x)).symm)).symm)
  have s12 : ∀ x y : α, x = (y ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (y) (((s10 (y) (x)).symm).symm)) ((hAx (x) (y) (y)).symm)).symm)
  exact fun x y => (s12 (x) (y))

theorem atomic_137_116 : Implies Eq137 Eq116 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_137_158 : Implies Eq137 Eq158 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z w : α, (x ▷ y) = ((x ▷ z) ▷ (x ▷ ((w ▷ z) ▷ y))) := fun x y z w => (Eq.trans (congrR (x) (((hAx (y) (z) (w)).symm).symm)) (hLD (x) (z) (((w ▷ z) ▷ y))))
  have s10 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((hAx (y) (x) (x)).symm).symm)) ((s3 (x) (y) (x) (x)).symm)).symm)
  have s12 : ∀ x y : α, x = (y ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (y) (((s10 (y) (x)).symm).symm)) ((hAx (x) (y) (y)).symm)).symm)
  have s16 : ∀ x y z : α, (x ▷ y) = ((z ▷ x) ▷ y) := fun x y z => (Eq.trans (congrR (x) (((s12 (y) ((z ▷ x))).symm).symm)) ((hAx (((z ▷ x) ▷ y)) (x) (z)).symm))
  exact fun x y => ((Eq.trans ((s16 (y) ((y ▷ x)) (x)).symm) ((s12 (x) (y)).symm)).symm)

theorem atomic_137_165 : Implies Eq137 Eq165 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z w : α, (x ▷ y) = ((x ▷ z) ▷ (x ▷ ((w ▷ z) ▷ y))) := fun x y z w => (Eq.trans (congrR (x) (((hAx (y) (z) (w)).symm).symm)) (hLD (x) (z) (((w ▷ z) ▷ y))))
  have s10 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((hAx (y) (x) (x)).symm).symm)) ((s3 (x) (y) (x) (x)).symm)).symm)
  have s12 : ∀ x y : α, x = (y ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (y) (((s10 (y) (x)).symm).symm)) ((hAx (x) (y) (y)).symm)).symm)
  have s16 : ∀ x y z : α, (x ▷ y) = ((z ▷ x) ▷ y) := fun x y z => (Eq.trans (congrR (x) (((s12 (y) ((z ▷ x))).symm).symm)) ((hAx (((z ▷ x) ▷ y)) (x) (z)).symm))
  exact fun x y => ((Eq.trans ((s16 (x) ((x ▷ x)) (y)).symm) ((s12 (x) (x)).symm)).symm)

theorem atomic_137_193 : Implies Eq137 Eq193 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z w : α, (x ▷ y) = ((x ▷ z) ▷ (x ▷ ((w ▷ z) ▷ y))) := fun x y z w => (Eq.trans (congrR (x) (((hAx (y) (z) (w)).symm).symm)) (hLD (x) (z) (((w ▷ z) ▷ y))))
  have s10 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((hAx (y) (x) (x)).symm).symm)) ((s3 (x) (y) (x) (x)).symm)).symm)
  have s12 : ∀ x y : α, x = (y ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (y) (((s10 (y) (x)).symm).symm)) ((hAx (x) (y) (y)).symm)).symm)
  have s16 : ∀ x y z : α, (x ▷ y) = ((z ▷ x) ▷ y) := fun x y z => (Eq.trans (congrR (x) (((s12 (y) ((z ▷ x))).symm).symm)) ((hAx (((z ▷ x) ▷ y)) (x) (z)).symm))
  exact fun x y z => ((Eq.trans ((s16 (z) ((z ▷ x)) (y)).symm) ((s12 (x) (z)).symm)).symm)

theorem atomic_137_394 : Implies Eq137 Eq394 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z w : α, (x ▷ y) = ((x ▷ z) ▷ (x ▷ ((w ▷ z) ▷ y))) := fun x y z w => (Eq.trans (congrR (x) (((hAx (y) (z) (w)).symm).symm)) (hLD (x) (z) (((w ▷ z) ▷ y))))
  have s10 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((hAx (y) (x) (x)).symm).symm)) ((s3 (x) (y) (x) (x)).symm)).symm)
  have s12 : ∀ x y : α, x = (y ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR (y) (((s10 (y) (x)).symm).symm)) ((hAx (x) (y) (y)).symm)).symm)
  have s16 : ∀ x y z : α, (x ▷ y) = ((z ▷ x) ▷ y) := fun x y z => (Eq.trans (congrR (x) (((s12 (y) ((z ▷ x))).symm).symm)) ((hAx (((z ▷ x) ▷ y)) (x) (z)).symm))
  exact fun x y z => (s16 (x) (y) (z))

theorem atomic_138_1 : Implies Eq138 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_139_1 : Implies Eq139 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_140_1 : Implies Eq140 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_141_12 : Implies Eq141 Eq12 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans (congrR (y) (congrL (x) (((hAx (z) (((x ▷ x) ▷ z)) (x)).symm).symm))) ((hAx (x) (y) (((x ▷ x) ▷ z))).symm)).symm)
  exact fun x y => (s3 (x) (y) (x))

theorem atomic_142_1 : Implies Eq142 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_143_1 : Implies Eq143 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_144_1 : Implies Eq144 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_145_12 : Implies Eq145 Eq12 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, (x ▷ y) = ((z ▷ x) ▷ (z ▷ (w ▷ y))) := fun x y z w => (Eq.trans (((hAx ((x ▷ y)) (z) (x) (w)).symm).symm) (Eq.trans (congrR (z) ((hLD (x) (w) (y)).symm)) (hLD (z) (x) ((w ▷ y)))))
  have s3 : ∀ x y z w : α, (x ▷ y) = (x ▷ (z ▷ (w ▷ y))) := fun x y z w => (Eq.trans (((hAx ((x ▷ y)) ((x ▷ z)) (x) (w)).symm).symm) (Eq.trans (congrR ((x ▷ z)) ((hLD (x) (w) (y)).symm)) ((hLD (x) (z) ((w ▷ y))).symm)))
  have s4 : ∀ x y z w : α, (x ▷ y) = ((z ▷ w) ▷ y) := fun x y z w => (Eq.trans (Eq.trans (((s3 (x) (y) (z) (w)).symm).symm) (Eq.trans (congrR (x) (((hLD (z) (w) (y)).symm).symm)) (hLD (x) ((z ▷ w)) ((z ▷ y))))) ((s2 ((z ▷ w)) (y) (x) (z)).symm))
  have s6 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => (Eq.trans (((hAx (x) (((x ▷ x) ▷ z)) (x) (x)).symm).symm) (Eq.trans ((hLD ((x ▷ x)) (z) (x)).symm) ((s4 (y) ((z ▷ x)) (x) (x)).symm)))
  exact fun x y => (s6 (x) (y) (x))

theorem atomic_146_1 : Implies Eq146 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_147_1 : Implies Eq147 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_148_1 : Implies Eq148 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_149_1 : Implies Eq149 Eq1 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans (hAx (x) (x) (x) (x) (x)) ((hAx (y) (x) (x) (x) (x)).symm))

theorem atomic_150_7 : Implies Eq150 Eq7 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x)).symm)).symm)
  exact fun x => (s3 (x))

theorem atomic_151_8 : Implies Eq151 Eq8 := by
  intro α _ hLD hAx
  have s5 : ∀ x y : α, x = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (((hLD (x) (x) (y)).symm).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s5 (x) (y))

theorem atomic_152_9 : Implies Eq152 Eq9 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (x ▷ (y ▷ (x ▷ x))) := fun x y => ((Eq.trans (congrL ((y ▷ (x ▷ x))) (((hAx (x) (x)).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s5 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s8 : ∀ x y z : α, (x ▷ ((x ▷ x) ▷ y)) = ((x ▷ x) ▷ ((z ▷ x) ▷ y)) := fun x y z => (Eq.trans (congrL (((x ▷ x) ▷ y)) (((hAx (x) (z)).symm).symm)) ((hLD ((x ▷ x)) ((z ▷ x)) (y)).symm))
  have s14 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((s5 ((x ▷ x))).symm)).symm)
  have s16 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ ((x ▷ x) ▷ y)) := fun x y => (Eq.trans (congrL ((x ▷ y)) (((s5 (x)).symm).symm)) ((hLD (x) ((x ▷ x)) (y)).symm))
  have s17 : ∀ x y : α, (x ▷ x) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (Eq.trans (congrR ((x ▷ y)) (((s5 (x)).symm).symm)) ((hLD (x) (y) ((x ▷ x))).symm)) ((s2 (x) (y)).symm)).symm)
  have s19 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s14 (y)).symm)).symm) (Eq.trans (congrR (x) ((s14 (y)).symm)) (hLD (x) (y) (y))))
  have s20 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrL ((x ▷ y)) ((s14 (x)).symm)).symm) (Eq.trans (congrL ((x ▷ y)) ((s14 (x)).symm)) ((hLD (x) (x) (y)).symm))).symm)
  have s27 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (Eq.trans (((s20 (x) (y)).symm).symm) (Eq.trans (congrL ((x ▷ y)) (((s17 (x) (y)).symm).symm)) ((s17 ((x ▷ y)) (x)).symm))) ((s19 (x) (y)).symm))
  have s39 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ (y ▷ y))) := fun x y => (Eq.trans (congrR (x) (((hAx (y) (y)).symm).symm)) ((s27 (x) ((y ▷ y))).symm))
  have s51 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (((s39 (x) ((y ▷ x))).symm).symm) (Eq.trans (((s16 (x) (((y ▷ x) ▷ (y ▷ x)))).symm).symm) (Eq.trans (((s8 (x) (((y ▷ x) ▷ (y ▷ x))) (x)).symm).symm) (Eq.trans ((s39 ((x ▷ x)) ((y ▷ x))).symm) ((hAx (x) (y)).symm))))).symm)
  exact fun x y => (s51 (x) (y))

theorem atomic_153_3 : Implies Eq153 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (x ▷ (y ▷ y)) := fun x y => ((Eq.trans (congrL ((y ▷ y)) (((hAx (x) (x)).symm).symm)) ((hAx ((x ▷ x)) (y)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((hAx (y) (y)).symm).symm)) ((hAx (x) ((y ▷ y))).symm)).symm)
  have s4 : ∀ x y : α, (x ▷ x) = (x ▷ y) := fun x y => ((Eq.trans (congrL (y) (((hAx (x) (x)).symm).symm)) ((s3 ((x ▷ x)) (y)).symm)).symm)
  have s5 : ∀ x y : α, x = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (((s2 ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((s4 (x) (y)).symm)) ((hAx (x) (x)).symm))).symm)
  have s6 : ∀ x y z : α, x = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (congrL (z) ((s4 (x) (y)).symm)) ((s3 (x) (z)).symm)).symm)
  have s9 : ∀ x y : α, x = (x ▷ y) := fun x y => (Eq.trans (((s6 (x) (y) (x)).symm).symm) (Eq.trans (((s5 (((x ▷ y) ▷ x)) (((x ▷ y) ▷ y))).symm).symm) (Eq.trans (((s2 ((((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ y))) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((hLD ((x ▷ y)) (x) (y)).symm)) ((hAx ((x ▷ y)) (x)).symm)))))
  exact fun x y => (s9 (x) (y))

theorem atomic_154_3 : Implies Eq154 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ x)) (((hAx (y) (x) (x)).symm).symm)) ((hAx (x) ((y ▷ y)) ((x ▷ x))).symm)).symm)
  have s3 : ∀ x y z : α, (x ▷ x) = (x ▷ (y ▷ z)) := fun x y z => ((Eq.trans (congrL ((y ▷ z)) (((s2 (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (y) (z)).symm)).symm)
  have s5 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s3 (x) ((x ▷ x)) (x)).symm).symm) (Eq.trans ((congrL (((x ▷ x) ▷ x)) ((s2 (x) (x)).symm)).symm) (Eq.trans (((s3 (((x ▷ x) ▷ x)) ((x ▷ x)) (x)).symm).symm) (Eq.trans ((hLD ((x ▷ x)) (x) (x)).symm) ((hAx (x) (x) (x)).symm))))).symm)
  have s7 : ∀ x y : α, x = (x ▷ y) := fun x y => (Eq.trans (((s5 (x)).symm).symm) (Eq.trans (((s3 (x) (y) (y)).symm).symm) (Eq.trans (((s5 ((x ▷ (y ▷ y)))).symm).symm) (Eq.trans (((s3 ((x ▷ (y ▷ y))) (x) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) (((hLD (x) (y) (y)).symm).symm)) ((hAx ((x ▷ y)) (x) (x)).symm))))))
  exact fun x y => (s7 (x) (y))

theorem atomic_155_9 : Implies Eq155 Eq9 := by
  intro α _ hLD hAx
  have s6 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (((hLD (x) (y) (x)).symm).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s6 (x) (y))

theorem atomic_156_3 : Implies Eq156 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (x ▷ y) := fun x y => (Eq.trans ((congrR (x) ((hAx (x) (y)).symm)).symm) (Eq.trans (congrL (((x ▷ y) ▷ (x ▷ y))) (((hAx (x) (y)).symm).symm)) ((hAx ((x ▷ y)) ((x ▷ y))).symm)))
  have s3 : ∀ x y z : α, x = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans ((s2 ((x ▷ y)) (z)).symm) ((hAx (x) (y)).symm)).symm)
  have s5 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((s3 ((x ▷ y)) (x) (((x ▷ y) ▷ y))).symm).symm) (Eq.trans ((hLD ((x ▷ y)) (x) (y)).symm) ((hAx (x) (y)).symm))).symm)
  exact fun x y => (s5 (x) (y))

theorem atomic_157_3 : Implies Eq157 Eq3 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) (x)).symm).symm) (Eq.trans ((hLD ((x ▷ y)) (x) (x)).symm) ((hAx (x) (y) (x)).symm))).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_158_7 : Implies Eq158 Eq7 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  exact fun x => (s3 (x))

theorem atomic_158_374 : Implies Eq158 Eq374 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (((x ▷ y) ▷ y) ▷ ((x ▷ y) ▷ x)) := fun x y => ((Eq.trans ((hLD ((x ▷ y)) (y) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s3 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s5 : ∀ x y z : α, (x ▷ ((x ▷ y) ▷ z)) = ((x ▷ y) ▷ ((y ▷ x) ▷ z)) := fun x y z => (Eq.trans (congrL (((x ▷ y) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD ((x ▷ y)) ((y ▷ x)) (z)).symm))
  have s13 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((s3 ((x ▷ x))).symm)).symm)
  have s15 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ ((x ▷ x) ▷ y)) := fun x y => (Eq.trans (congrL ((x ▷ y)) (((s3 (x)).symm).symm)) ((hLD (x) ((x ▷ x)) (y)).symm))
  have s17 : ∀ x y : α, ((x ▷ y) ▷ (x ▷ y)) = (((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ y)) := fun x y => (Eq.trans (((s13 ((x ▷ y))).symm).symm) (Eq.trans ((s13 ((x ▷ y))).symm) (hLD ((x ▷ y)) (x) (y))))
  have s18 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s13 (y)).symm)).symm) (Eq.trans (congrR (x) ((s13 (y)).symm)) (hLD (x) (y) (y))))
  have s37 : ∀ x y z : α, (x ▷ ((y ▷ y) ▷ z)) = ((x ▷ (y ▷ y)) ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((congrL ((x ▷ z)) ((s18 (x) (y)).symm)).symm) (Eq.trans (congrL ((x ▷ z)) ((s18 (x) (y)).symm)) ((hLD (x) ((y ▷ y)) (z)).symm))).symm)
  have s53 : ∀ x y z : α, (x ▷ (x ▷ (y ▷ z))) = (x ▷ ((x ▷ y) ▷ (x ▷ z))) := fun x y z => ((Eq.trans (Eq.trans (congrR (x) ((hLD (x) (y) (z)).symm)) (s15 (x) ((y ▷ z)))) ((s15 (x) ((y ▷ z))).symm)).symm)
  have s72 : ∀ x y : α, (x ▷ (x ▷ (y ▷ y))) = ((x ▷ y) ▷ y) := fun x y => (Eq.trans (((s53 (x) (y) (y)).symm).symm) (Eq.trans ((congrR (x) ((s17 (x) (y)).symm)).symm) (Eq.trans (congrL ((((x ▷ y) ▷ x) ▷ ((x ▷ y) ▷ y))) (((s2 (x) (y)).symm).symm)) ((hAx (((x ▷ y) ▷ y)) (((x ▷ y) ▷ x))).symm))))
  have s74 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ (y ▷ y)) ▷ (y ▷ y)) := fun x y => (Eq.trans (congrR (x) (congrR (x) (((hAx (y) (y)).symm).symm))) (s72 (x) ((y ▷ y))))
  have s84 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ y) ▷ (y ▷ y)) := fun x y => ((Eq.trans (Eq.trans (Eq.trans (Eq.trans (((s18 ((x ▷ y)) (y)).symm).symm) (Eq.trans ((congrR (((x ▷ y) ▷ y)) (s72 (x) (y))).symm) (Eq.trans (congrL ((x ▷ (x ▷ (y ▷ y)))) ((s72 (x) (y)).symm)) ((s18 (x) ((x ▷ (y ▷ y)))).symm)))) ((s53 (x) ((y ▷ y)) ((y ▷ y))).symm)) (s72 (x) ((y ▷ y)))) ((s74 (x) (y)).symm)).symm)
  have s99 : ∀ x y : α, x = ((x ▷ y) ▷ ((y ▷ y) ▷ x)) := fun x y => ((Eq.trans (((s37 ((x ▷ y)) (y) (x)).symm).symm) (Eq.trans (congrL (((x ▷ y) ▷ x)) ((s84 (x) (y)).symm)) ((hAx (x) ((x ▷ y))).symm))).symm)
  have s118 : ∀ x y : α, x = ((x ▷ (y ▷ y)) ▷ (y ▷ x)) := fun x y => ((Eq.trans (congrR ((x ▷ (y ▷ y))) (congrL (x) (((hAx (y) (y)).symm).symm))) ((s99 (x) ((y ▷ y))).symm)).symm)
  have s123 : ∀ x y : α, (x ▷ y) = ((x ▷ x) ▷ y) := fun x y => ((Eq.trans ((congrL (y) (congrR (x) ((hAx (x) (y)).symm))).symm) (Eq.trans ((congrL (y) ((s5 (x) (y) ((y ▷ x))).symm)).symm) (Eq.trans (congrR (((x ▷ y) ▷ ((y ▷ x) ▷ (y ▷ x)))) (((hAx (y) (x)).symm).symm)) ((s118 ((x ▷ y)) ((y ▷ x))).symm)))).symm)
  exact fun x y => (s123 (x) (y))

theorem atomic_159_25 : Implies Eq159 Eq25 := by
  intro α _ hLD hAx
  have s4 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = ((x ▷ (y ▷ z)) ▷ (x ▷ (z ▷ z))) := fun x y z => (Eq.trans (congrR (x) (((hAx (y) (z)).symm).symm)) (hLD (x) ((y ▷ z)) ((z ▷ z))))
  have s13 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrL (((x ▷ x) ▷ (x ▷ x))) (((s4 (x)).symm).symm)) ((hAx (x) ((x ▷ x))).symm))).symm)
  have s16 : ∀ x y : α, x = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (((s6 ((x ▷ y)) (y) (y)).symm).symm) (Eq.trans ((s13 (((x ▷ y) ▷ (y ▷ y)))).symm) ((hAx (x) (y)).symm))).symm)
  exact fun x y => (s16 (x) (y))

theorem atomic_160_8 : Implies Eq160 Eq8 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z w : α, x = ((x ▷ (y ▷ z)) ▷ (y ▷ (z ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ (y ▷ z))) (((hLD (y) (z) (w)).symm).symm)) ((hAx (x) ((y ▷ z)) ((y ▷ w))).symm)).symm)
  have s13 : ∀ x : α, x = (x ▷ x) := fun x => (Eq.trans (Eq.trans (((s4 (x) (x) (x) (x)).symm).symm) ((hLD (x) ((x ▷ x)) ((x ▷ x))).symm)) (congrR (x) ((hAx (x) (x) (x)).symm)))
  have s15 : ∀ x y : α, x = (x ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((s13 (x)).symm).symm)) ((hAx (x) (x) (y)).symm)).symm)
  exact fun x y => (s15 (x) (y))

theorem atomic_160_25 : Implies Eq160 Eq25 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ y) := fun x y z => ((Eq.trans (congrR ((x ▷ (y ▷ z))) (((hAx (y) (z) (x)).symm).symm)) ((hAx (x) ((y ▷ z)) ((z ▷ x))).symm)).symm)
  have s4 : ∀ x y z w : α, x = ((x ▷ (y ▷ z)) ▷ (y ▷ (z ▷ w))) := fun x y z w => ((Eq.trans (congrR ((x ▷ (y ▷ z))) (((hLD (y) (z) (w)).symm).symm)) ((hAx (x) ((y ▷ z)) ((y ▷ w))).symm)).symm)
  have s14 : ∀ x y : α, x = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans ((congrL (y) (congrR (x) ((s2 (y) (x) (x)).symm))).symm) (Eq.trans (congrR ((x ▷ ((y ▷ (x ▷ x)) ▷ x))) (((s4 (y) (x) (x) (x)).symm).symm)) ((s4 (x) ((y ▷ (x ▷ x))) (x) ((x ▷ x))).symm))).symm)
  exact fun x y => (s14 (x) (y))

theorem atomic_160_158 : Implies Eq160 Eq158 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (x))

theorem atomic_160_208 : Implies Eq160 Eq208 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ y) := fun x y z => ((Eq.trans (congrR ((x ▷ (y ▷ z))) (((hAx (y) (z) (x)).symm).symm)) ((hAx (x) ((y ▷ z)) ((z ▷ x))).symm)).symm)
  exact fun x y => (s2 (x) (y) (x))

theorem atomic_160_214 : Implies Eq160 Eq214 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((x ▷ (y ▷ z)) ▷ y) := fun x y z => ((Eq.trans (congrR ((x ▷ (y ▷ z))) (((hAx (y) (z) (x)).symm).symm)) ((hAx (x) ((y ▷ z)) ((z ▷ x))).symm)).symm)
  exact fun x y z => (s2 (x) (y) (z))

theorem atomic_161_9 : Implies Eq161 Eq9 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (((hLD (x) (y) (x)).symm).symm) ((hAx (x) (y) (x)).symm)).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_161_380 : Implies Eq161 Eq380 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (((x ▷ y) ▷ z) ▷ y) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hAx (y) (x) (x)).symm).symm)) ((hAx ((x ▷ y)) (z) ((y ▷ x))).symm)).symm)
  have s3 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => ((Eq.trans (((hLD (x) (y) (x)).symm).symm) ((hAx (x) (y) (x)).symm)).symm)
  have s11 : ∀ x y : α, (x ▷ y) = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((hAx (y) (x) (x)).symm).symm)) ((s3 ((x ▷ y)) ((y ▷ x))).symm)).symm)
  have s13 : ∀ x y z : α, (x ▷ (x ▷ y)) = (x ▷ ((z ▷ x) ▷ y)) := fun x y z => (Eq.trans (congrL ((x ▷ y)) (((s3 (x) (z)).symm).symm)) ((hLD (x) ((z ▷ x)) (y)).symm))
  have s14 : ∀ x y z : α, (x ▷ (y ▷ (z ▷ x))) = ((x ▷ y) ▷ x) := fun x y z => ((Eq.trans (congrR ((x ▷ y)) (((s3 (x) (z)).symm).symm)) ((hLD (x) (y) ((z ▷ x))).symm)).symm)
  have s18 : ∀ x y z : α, ((x ▷ y) ▷ (z ▷ y)) = (((x ▷ y) ▷ z) ▷ (x ▷ y)) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((s11 (x) (y)).symm).symm)) ((hLD ((x ▷ y)) (z) (y)).symm)).symm)
  have s20 : ∀ x y z : α, (x ▷ y) = ((x ▷ (y ▷ z)) ▷ y) := fun x y z => ((Eq.trans (congrL (y) (((hLD (x) (y) (z)).symm).symm)) ((s2 (x) (y) ((x ▷ z))).symm)).symm)
  have s21 : ∀ x y z : α, (x ▷ (y ▷ z)) = ((x ▷ y) ▷ (y ▷ z)) := fun x y z => ((Eq.trans (congrL ((y ▷ z)) (congrR (x) (((hAx (y) (z) (x)).symm).symm))) ((s20 (x) ((y ▷ z)) ((x ▷ y))).symm)).symm)
  have s29 : ∀ x y z w : α, x = (x ▷ (y ▷ (z ▷ (w ▷ x)))) := fun x y z w => (Eq.trans (((hAx (x) (y) ((x ▷ z))).symm).symm) (Eq.trans (congrR ((x ▷ y)) ((s14 (x) (z) (w)).symm)) ((hLD (x) (y) ((z ▷ (w ▷ x)))).symm)))
  have s30 : ∀ x y z : α, ((x ▷ y) ▷ x) = ((x ▷ (y ▷ z)) ▷ x) := fun x y z => (Eq.trans (Eq.trans (((s20 ((x ▷ y)) (x) (z)).symm).symm) (Eq.trans (congrL (x) ((hLD (x) (y) (z)).symm)) ((s14 (x) ((y ▷ z)) (x)).symm))) (s14 (x) ((y ▷ z)) (x)))
  have s34 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => ((Eq.trans (Eq.trans (Eq.trans (Eq.trans (congrL ((x ▷ y)) (((s11 (x) (y)).symm).symm)) ((s14 ((x ▷ y)) (y) (x)).symm)) (s14 ((x ▷ y)) (y) (x))) ((s18 (x) (y) (y)).symm)) ((s21 (x) (y) (y)).symm)).symm)
  have s40 : ∀ x y : α, (x ▷ x) = ((x ▷ y) ▷ x) := fun x y => (Eq.trans (Eq.trans (Eq.trans (congrL (x) (((s29 (x) (y) (x) (x)).symm).symm)) ((s14 (x) ((y ▷ (x ▷ (x ▷ x)))) (x)).symm)) (s14 (x) ((y ▷ (x ▷ (x ▷ x)))) (x))) ((s30 (x) (y) ((x ▷ (x ▷ x)))).symm))
  have s42 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (Eq.trans (congrL ((x ▷ y)) (((hAx (x) (y) (x)).symm).symm)) ((s40 ((x ▷ y)) ((x ▷ x))).symm)) ((s34 (x) (y)).symm))
  have s44 : ∀ x y z : α, (x ▷ (x ▷ y)) = ((x ▷ z) ▷ (x ▷ y)) := fun x y z => ((Eq.trans (((s21 ((x ▷ z)) (x) (y)).symm).symm) (Eq.trans (congrL ((x ▷ y)) ((s40 (x) (z)).symm)) ((hLD (x) (x) (y)).symm))).symm)
  have s52 : ∀ x y : α, (x ▷ y) = (x ▷ (x ▷ (y ▷ y))) := fun x y => (Eq.trans (congrR (x) (((hAx (y) (y) (y)).symm).symm)) ((s42 (x) ((y ▷ y))).symm))
  have s54 : ∀ x y z : α, (x ▷ y) = (x ▷ (z ▷ (x ▷ y))) := fun x y z => (Eq.trans (((s52 (x) (y)).symm).symm) (Eq.trans (((s44 (x) ((y ▷ y)) (z)).symm).symm) (Eq.trans (congrR ((x ▷ z)) ((s42 (x) (y)).symm)) ((hLD (x) (z) ((x ▷ y))).symm))))
  have s55 : ∀ x y z : α, (x ▷ y) = (x ▷ (z ▷ (z ▷ y))) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans (congrR (x) (((s42 (z) (y)).symm).symm)) (hLD (x) (z) ((y ▷ y)))) ((s44 (x) ((y ▷ y)) (z)).symm)) ((s52 (x) (y)).symm)).symm)
  have s63 : ∀ x y z : α, (x ▷ y) = ((x ▷ z) ▷ y) := fun x y z => ((Eq.trans (Eq.trans (Eq.trans (((s54 ((x ▷ z)) (y) (x)).symm).symm) ((hLD (x) (z) (((x ▷ z) ▷ y))).symm)) (congrR (x) ((s13 (z) (y) (x)).symm))) ((s55 (x) (y) (z)).symm)).symm)
  exact fun x y z => (s63 (x) (y) (z))

theorem atomic_162_3 : Implies Eq162 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, x = ((x ▷ (y ▷ z)) ▷ w) := fun x y z w => ((Eq.trans (congrR ((x ▷ (y ▷ z))) (((hAx (w) (z) (y)).symm).symm)) ((hAx (x) ((y ▷ z)) ((w ▷ z))).symm)).symm)
  have s3 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((s2 ((x ▷ y)) (x) (x) ((x ▷ (y ▷ x)))).symm).symm) (Eq.trans (congrL ((x ▷ (y ▷ x))) ((hLD (x) (y) (x)).symm)) ((hAx (x) ((y ▷ x)) (x)).symm))).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_163_3 : Implies Eq163 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans (((hAx (((x ▷ y) ▷ z)) ((x ▷ x)) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((hAx ((x ▷ y)) (z) (x)).symm)) ((hAx (x) (y) (x)).symm))).symm)
  have s3 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((s2 ((x ▷ y)) (x) (((x ▷ y) ▷ x))).symm).symm) (Eq.trans ((hLD ((x ▷ y)) (x) (x)).symm) ((hAx (x) (y) (x)).symm))).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_164_3 : Implies Eq164 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans ((hLD ((x ▷ y)) (x) (x)).symm) ((hAx (x) (y) (x) (x)).symm))).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_165_103 : Implies Eq165 Eq103 := by
  intro α _ hLD hAx
  have s4 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ ((y ▷ x) ▷ z)) = ((y ▷ x) ▷ ((x ▷ x) ▷ z)) := fun x y z => (Eq.trans (congrL (((y ▷ x) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD ((y ▷ x)) ((x ▷ x)) (z)).symm))
  have s13 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((s4 ((x ▷ x))).symm)).symm)
  have s17 : ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ x)) := fun x y => ((Eq.trans (((s7 (x) (y) (x)).symm).symm) (Eq.trans (congrR ((y ▷ x)) ((s13 (x)).symm)) ((hAx (x) (y)).symm))).symm)
  exact fun x y => (s17 (x) (y))

theorem atomic_165_363 : Implies Eq165 Eq363 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (((y ▷ x) ▷ x) ▷ ((y ▷ x) ▷ x)) := fun x y => ((Eq.trans ((hLD ((y ▷ x)) (x) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s7 : ∀ x y z : α, (x ▷ ((y ▷ x) ▷ z)) = ((y ▷ x) ▷ ((x ▷ x) ▷ z)) := fun x y z => (Eq.trans (congrL (((y ▷ x) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD ((y ▷ x)) ((x ▷ x)) (z)).symm))
  have s13 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((s4 ((x ▷ x))).symm)).symm)
  have s17 : ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ x)) := fun x y => ((Eq.trans (((s7 (x) (y) (x)).symm).symm) (Eq.trans (congrR ((y ▷ x)) ((s13 (x)).symm)) ((hAx (x) (y)).symm))).symm)
  have s24 : ∀ x y : α, (x ▷ x) = ((y ▷ x) ▷ x) := fun x y => (Eq.trans ((congrR (x) ((s3 (x) (y)).symm)).symm) (Eq.trans (congrL ((((y ▷ x) ▷ x) ▷ ((y ▷ x) ▷ x))) (((s17 (x) (y)).symm).symm)) ((hAx (((y ▷ x) ▷ x)) (x)).symm)))
  exact fun x y => (s24 (x) (y))

theorem atomic_165_384 : Implies Eq165 Eq384 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (((y ▷ x) ▷ x) ▷ ((y ▷ x) ▷ x)) := fun x y => ((Eq.trans ((hLD ((y ▷ x)) (x) (x)).symm) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = ((x ▷ (z ▷ y)) ▷ (x ▷ (y ▷ y))) := fun x y z => (Eq.trans (congrR (x) (((hAx (y) (z)).symm).symm)) (hLD (x) ((z ▷ y)) ((y ▷ y))))
  have s7 : ∀ x y z : α, (x ▷ ((y ▷ x) ▷ z)) = ((y ▷ x) ▷ ((x ▷ x) ▷ z)) := fun x y z => (Eq.trans (congrL (((y ▷ x) ▷ z)) (((hAx (x) (y)).symm).symm)) ((hLD ((y ▷ x)) ((x ▷ x)) (z)).symm))
  have s8 : ∀ x y z : α, ((x ▷ y) ▷ (z ▷ (y ▷ y))) = (((x ▷ y) ▷ z) ▷ y) := fun x y z => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hAx (y) (x)).symm).symm)) ((hLD ((x ▷ y)) (z) ((y ▷ y))).symm)).symm)
  have s13 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((hAx (x) (x)).symm).symm)) ((s4 ((x ▷ x))).symm)).symm)
  have s14 : ∀ x y : α, (x ▷ y) = (((x ▷ y) ▷ x) ▷ y) := fun x y => (Eq.trans (Eq.trans (congrR (x) (((s4 (y)).symm).symm)) (hLD (x) (y) ((y ▷ y)))) (s8 (x) (y) (x)))
  have s16 : ∀ x y : α, (x ▷ (y ▷ (x ▷ x))) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s4 (x)).symm).symm)) ((hLD (x) (y) ((x ▷ x))).symm)).symm)
  have s17 : ∀ x y : α, x = (x ▷ ((y ▷ x) ▷ x)) := fun x y => ((Eq.trans (((s7 (x) (y) (x)).symm).symm) (Eq.trans (congrR ((y ▷ x)) ((s13 (x)).symm)) ((hAx (x) (y)).symm))).symm)
  have s24 : ∀ x y : α, (x ▷ x) = ((y ▷ x) ▷ x) := fun x y => (Eq.trans ((congrR (x) ((s3 (x) (y)).symm)).symm) (Eq.trans (congrL ((((y ▷ x) ▷ x) ▷ ((y ▷ x) ▷ x))) (((s17 (x) (y)).symm).symm)) ((hAx (((y ▷ x) ▷ x)) (x)).symm)))
  have s54 : ∀ x y : α, (x ▷ y) = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (Eq.trans ((congrL (y) ((s14 (y) (x)).symm)).symm) (Eq.trans ((s8 ((y ▷ x)) (y) (x)).symm) (Eq.trans (congrL ((x ▷ (y ▷ y))) ((s16 (y) (x)).symm)) ((s24 ((x ▷ (y ▷ y))) (y)).symm)))) ((s6 (x) (y) (y)).symm)).symm)
  exact fun x y => (s54 (x) (y))

theorem atomic_166_2 : Implies Eq166 Eq2 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s11 : ∀ x : α, (x ▷ x) = (x ▷ ((x ▷ x) ▷ x)) := fun x => ((Eq.trans (congrL (((x ▷ x) ▷ x)) (((s3 (x)).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s15 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ ((x ▷ x) ▷ y)) := fun x y => (Eq.trans (congrL ((x ▷ y)) (((s3 (x)).symm).symm)) ((hLD (x) ((x ▷ x)) (y)).symm))
  have s16 : ∀ x y : α, (x ▷ (y ▷ (x ▷ x))) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrR ((x ▷ y)) (((s3 (x)).symm).symm)) ((hLD (x) (y) ((x ▷ x))).symm)).symm)
  have s17 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s11 (x)).symm).symm) (Eq.trans ((congrR (x) (s16 (x) (x))).symm) (Eq.trans ((congrR (x) ((s15 (x) ((x ▷ x))).symm)).symm) (Eq.trans (((s15 (x) (((x ▷ x) ▷ (x ▷ x)))).symm).symm) (Eq.trans (congrR (x) ((s3 ((x ▷ x))).symm)) ((s3 (x)).symm)))))).symm)
  exact fun x => (s17 (x))

theorem atomic_167_1 : Implies Eq167 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = ((z ▷ (x ▷ y)) ▷ y) := fun x y z => ((Eq.trans (congrR ((z ▷ (x ▷ y))) (((hAx (y) (x) (x)).symm).symm)) ((hAx ((x ▷ y)) (z) ((y ▷ x))).symm)).symm)
  have s11 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((s2 (x) (y) (z)).symm).symm) (Eq.trans (congrL (y) (((hLD (z) (x) (y)).symm).symm)) ((s2 (z) (y) ((z ▷ x))).symm)))
  have s12 : ∀ x y z : α, x = (y ▷ (x ▷ z)) := fun x y z => (Eq.trans (((hAx (x) (x) (z)).symm).symm) ((s11 (y) ((x ▷ z)) ((x ▷ x))).symm))
  have s13 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (((s12 (x) (x) (x)).symm).symm) (Eq.trans ((s11 (y) ((x ▷ x)) (x)).symm) (hLD (y) (x) (x)))) ((s12 (y) ((y ▷ x)) (x)).symm))
  exact fun x y => (s13 (x) (y))

theorem atomic_168_12 : Implies Eq168 Eq12 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ x) = (y ▷ x) := fun x y => (Eq.trans ((congrR (x) ((hAx (x) (y)).symm)).symm) (Eq.trans (congrL (((y ▷ x) ▷ (y ▷ x))) (((hAx (x) (y)).symm).symm)) ((hAx ((y ▷ x)) ((y ▷ x))).symm)))
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans ((s2 ((z ▷ x)) (y)).symm) ((hAx (x) (z)).symm)).symm)
  exact fun x y => (s3 (x) (y) (x))

theorem atomic_169_13 : Implies Eq169 Eq13 := by
  intro α _ hLD hAx
  have s6 : ∀ x y : α, x = (y ▷ (x ▷ y)) := fun x y => ((Eq.trans (((hLD (y) (x) (y)).symm).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s6 (x) (y))

theorem atomic_170_1 : Implies Eq170 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans ((hLD ((x ▷ y)) (x) (x)).symm) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s3 (x) (y))

theorem atomic_171_12 : Implies Eq171 Eq12 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (y ▷ (x ▷ x)) := fun x y => ((Eq.trans (((hLD (y) (x) (x)).symm).symm) ((hAx (x) (y) (y)).symm)).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_172_1 : Implies Eq172 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, x = (((y ▷ z) ▷ x) ▷ w) := fun x y z w => ((Eq.trans (congrR (((y ▷ z) ▷ x)) (((hAx (w) (z) (y)).symm).symm)) ((hAx (x) ((y ▷ z)) ((z ▷ w))).symm)).symm)
  have s5 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (((hAx (x) (x) (y)).symm).symm) (hLD ((x ▷ x)) (y) (x))) ((s2 (y) (x) (x) (((x ▷ x) ▷ x))).symm))
  exact fun x y => (s5 (x) (y))

theorem atomic_173_1 : Implies Eq173 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ y) := fun x y => ((Eq.trans (((hAx ((y ▷ y)) ((x ▷ (x ▷ x))) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((hAx ((x ▷ x)) (x) (y)).symm)) ((hAx (x) (x) (x)).symm))).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((s2 ((x ▷ y)) (x)).symm)) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s4 (x) (y))

theorem atomic_174_1 : Implies Eq174 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans (((hAx ((y ▷ z)) ((x ▷ (x ▷ x))) (x) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((hAx ((x ▷ x)) (x) (y) (z)).symm)) ((hAx (x) (x) (x) (x)).symm))).symm)
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) (Eq.trans (congrL ((x ▷ x)) ((s2 ((x ▷ y)) (x) (x)).symm)) ((hAx (y) (x) (x) (x)).symm)))
  exact fun x y => (s3 (x) (y))

theorem atomic_175_12 : Implies Eq175 Eq12 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ (x ▷ x)) := fun x y => ((Eq.trans (congrL ((x ▷ x)) (((hAx (y) (y)).symm).symm)) ((hAx (x) ((y ▷ y))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_176_13 : Implies Eq176 Eq13 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ (x ▷ (y ▷ y))) := fun x y => ((Eq.trans (congrL ((x ▷ (y ▷ y))) (((hAx (y) (y)).symm).symm)) ((hAx (x) ((y ▷ y))).symm)).symm)
  have s5 : ∀ x : α, x = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((hLD (x) (x) (x)).symm).symm) ((hAx (x) (x)).symm)).symm)
  have s14 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => (Eq.trans (Eq.trans (((s2 (x) (y)).symm).symm) (hLD (y) (x) ((y ▷ y)))) (congrR ((y ▷ x)) ((s5 (y)).symm)))
  have s28 : ∀ x y : α, x = (y ▷ (x ▷ y)) := fun x y => ((Eq.trans (congrL ((x ▷ y)) (((s14 (y) (x)).symm).symm)) ((s14 (x) ((x ▷ y))).symm)).symm)
  exact fun x y => (s28 (x) (y))

theorem atomic_177_1 : Implies Eq177 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ y) := fun x y => ((Eq.trans (((hAx ((y ▷ y)) (x) (((x ▷ x) ▷ x))).symm).symm) (Eq.trans (congrR ((x ▷ x)) ((hAx ((x ▷ x)) (y) (x)).symm)) ((hAx (x) (x) (x)).symm))).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) (Eq.trans (congrR ((x ▷ x)) ((s2 ((y ▷ x)) (x)).symm)) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s4 (x) (y))

theorem atomic_178_15 : Implies Eq178 Eq15 := by
  intro α _ hLD hAx
  have s5 : ∀ x y : α, x = (y ▷ (y ▷ x)) := fun x y => ((Eq.trans (((hLD (y) (y) (x)).symm).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s5 (x) (y))

theorem atomic_179_1 : Implies Eq179 Eq1 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_180_1 : Implies Eq180 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_181_12 : Implies Eq181 Eq12 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx ((x ▷ y)) (x) (z)).symm).symm) (Eq.trans (congrR ((x ▷ x)) (((hLD (z) (x) (y)).symm).symm)) ((hAx ((z ▷ y)) (x) ((z ▷ x))).symm)))
  have s11 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => (Eq.trans (((hAx (x) (x) (z)).symm).symm) ((s4 (y) ((z ▷ x)) ((x ▷ x))).symm))
  exact fun x y => (s11 (x) (y) (x))

theorem atomic_182_1 : Implies Eq182 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_183_1 : Implies Eq183 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_184_1 : Implies Eq184 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_185_12 : Implies Eq185 Eq12 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ (x ▷ x)) := fun x y => ((Eq.trans (congrL ((x ▷ x)) (((hAx (y) (x) (x)).symm).symm)) ((hAx (x) ((x ▷ x)) ((y ▷ y))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_186_1 : Implies Eq186 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, x = (y ▷ (x ▷ (z ▷ w))) := fun x y z w => ((Eq.trans (congrL ((x ▷ (z ▷ w))) (((hAx (y) (z) (w)).symm).symm)) ((hAx (x) ((z ▷ w)) ((y ▷ z))).symm)).symm)
  have s4 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((s2 ((x ▷ y)) (((y ▷ x) ▷ x)) (x) (x)).symm).symm) (Eq.trans (congrR (((y ▷ x) ▷ x)) ((hLD (x) (y) (x)).symm)) ((hAx (x) ((y ▷ x)) (x)).symm))).symm)
  have s5 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (Eq.trans (((s4 (x) (x)).symm).symm) (Eq.trans (((s2 ((x ▷ x)) (y) ((x ▷ x)) (x)).symm).symm) (Eq.trans (congrR (y) ((hAx ((x ▷ x)) (x) (x)).symm)) (hLD (y) (x) (x))))) ((s4 ((y ▷ x)) ((y ▷ x))).symm)) ((s4 (y) (x)).symm))
  exact fun x y => (s5 (x) (y))

theorem atomic_187_1 : Implies Eq187 Eq1 := by
  intro α _ hLD hAx
  have s7 : ∀ x y : α, x = (x ▷ (y ▷ y)) := fun x y => (Eq.trans (((hAx (x) (x) (y)).symm).symm) ((hLD (x) (y) (y)).symm))
  have s13 : ∀ x y : α, x = (y ▷ x) := fun x y => ((Eq.trans (((s7 ((y ▷ x)) (x)).symm).symm) ((hAx (x) (y) (x)).symm)).symm)
  have s14 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s13 (x) (x)).symm).symm) (Eq.trans (((hAx ((x ▷ x)) (x) (x)).symm).symm) (Eq.trans (((s13 (((x ▷ x) ▷ ((x ▷ x) ▷ x))) (y)).symm).symm) (Eq.trans (congrR (y) ((hAx ((x ▷ x)) (x) (x)).symm)) ((s7 (y) (x)).symm)))))
  exact fun x y => (s14 (x) (y))

theorem atomic_188_1 : Implies Eq188 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans (((hAx ((y ▷ z)) (x) (x) (((x ▷ x) ▷ x))).symm).symm) (Eq.trans (congrR ((x ▷ x)) ((hAx ((x ▷ x)) (y) (z) (x)).symm)) ((hAx (x) (x) (x) (x)).symm))).symm)
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) (Eq.trans (congrR ((x ▷ x)) ((s2 ((y ▷ x)) (x) (x)).symm)) ((hAx (y) (x) (x) (x)).symm)))
  exact fun x y => (s3 (x) (y))

theorem atomic_189_12 : Implies Eq189 Eq12 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => ((Eq.trans ((congrL ((z ▷ x)) ((hAx (y) (z) (x)).symm)).symm) (Eq.trans (congrL ((z ▷ x)) ((hLD (z) (x) (y)).symm)) ((hAx (x) (z) ((x ▷ y))).symm))).symm)
  exact fun x y => (s3 (x) (y) (x))

theorem atomic_190_1 : Implies Eq190 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_191_1 : Implies Eq191 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_192_1 : Implies Eq192 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_193_137 : Implies Eq193 Eq137 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, x = (y ▷ ((z ▷ y) ▷ x)) := fun x y z => ((Eq.trans (congrL (((z ▷ y) ▷ x)) (((hAx (y) (x) (z)).symm).symm)) ((hAx (x) ((x ▷ z)) ((z ▷ y))).symm)).symm)
  exact fun x y z => (s2 (x) (y) (z))

theorem atomic_194_1 : Implies Eq194 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_195_1 : Implies Eq195 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_196_1 : Implies Eq196 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_197_12 : Implies Eq197 Eq12 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx ((x ▷ y)) (x) (x) (z)).symm).symm) (Eq.trans (congrR ((x ▷ x)) (((hLD (z) (x) (y)).symm).symm)) ((hAx ((z ▷ y)) (x) (x) ((z ▷ x))).symm)))
  have s4 : ∀ x y z : α, x = (y ▷ (z ▷ x)) := fun x y z => (Eq.trans (((hAx (x) (x) (x) (z)).symm).symm) ((s2 (y) ((z ▷ x)) ((x ▷ x))).symm))
  exact fun x y => (s4 (x) (y) (x))

theorem atomic_198_1 : Implies Eq198 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_199_1 : Implies Eq199 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_200_1 : Implies Eq200 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_201_1 : Implies Eq201 Eq1 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans (hAx (x) (x) (x) (x) (x)) ((hAx (y) (x) (x) (x) (x)).symm))

theorem atomic_202_0 : Implies Eq202 Eq0 := by
  intro α _ hLD hAx
  exact fun x => rfl

theorem atomic_203_3 : Implies Eq203 Eq3 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans ((congrL (((x ▷ (x ▷ x)) ▷ x)) ((hAx (x) (x)).symm)).symm) (Eq.trans ((hLD ((x ▷ (x ▷ x))) (x) (x)).symm) ((hAx (x) ((x ▷ x))).symm)))).symm)
  have s4 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((s3 (x)).symm)).symm) (Eq.trans ((congrL (y) ((s3 ((x ▷ x))).symm)).symm) (Eq.trans (congrL (y) ((hLD (x) (x) (x)).symm)) ((hAx (x) (y)).symm)))).symm)
  exact fun x y => (s4 (x) (y))

theorem atomic_204_22 : Implies Eq204 Eq22 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e204_implies_e22 hLD hAx

theorem atomic_205_2 : Implies Eq205 Eq2 := by
  intro α _ hLD hAx
  have s4 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (((hLD (x) ((x ▷ (x ▷ x))) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  exact fun x => (s4 (x))

theorem atomic_206_3 : Implies Eq206 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL (((x ▷ (x ▷ x)) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD ((x ▷ (x ▷ x))) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s8 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((hAx (x) (x) ((x ▷ (x ▷ x)))).symm)).symm) (Eq.trans (congrL (y) ((s2 ((x ▷ (x ▷ x)))).symm)) ((hAx (x) (x) (y)).symm))).symm)
  exact fun x y => (s8 (x) (y))

theorem atomic_207_22 : Implies Eq207 Eq22 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrL (x) (congrR (x) (((hAx (x) (x)).symm).symm))) ((hAx (x) ((x ▷ (x ▷ x)))).symm)).symm)
  exact fun x => (s2 (x))

theorem atomic_208_2 : Implies Eq208 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((x ▷ y) ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrL ((y ▷ (x ▷ y))) (congrR (x) (((hAx (y) (x)).symm).symm))) ((hAx (x) ((y ▷ (x ▷ y)))).symm)).symm)
  have s11 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s13 : ∀ x : α, x = (x ▷ (x ▷ (x ▷ x))) := fun x => (Eq.trans (((s2 (x) (x)).symm).symm) ((hLD (x) (x) ((x ▷ x))).symm))
  have s17 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => (Eq.trans ((congrL (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrL (x) (congrR ((x ▷ (x ▷ x))) (((s13 (x)).symm).symm))) ((hAx ((x ▷ (x ▷ x))) (x)).symm)))
  have s21 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s17 (x)).symm).symm) (Eq.trans ((congrR (x) (congrR (x) ((s13 (x)).symm))).symm) (Eq.trans ((congrR (x) ((s11 (x) (x) (x) ((x ▷ x))).symm)).symm) (Eq.trans (congrL (((x ▷ (x ▷ x)) ▷ (x ▷ (x ▷ (x ▷ x))))) (((s13 (x)).symm).symm)) ((s2 (x) ((x ▷ (x ▷ x)))).symm))))).symm)
  exact fun x => (s21 (x))

theorem atomic_208_260 : Implies Eq208 Eq260 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((x ▷ y) ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans (congrL ((y ▷ (x ▷ y))) (congrR (x) (((hAx (y) (x)).symm).symm))) ((hAx (x) ((y ▷ (x ▷ y)))).symm)).symm)
  have s11 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s13 : ∀ x : α, x = (x ▷ (x ▷ (x ▷ x))) := fun x => (Eq.trans (((s2 (x) (x)).symm).symm) ((hLD (x) (x) ((x ▷ x))).symm))
  have s17 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => (Eq.trans ((congrL (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrL (x) (congrR ((x ▷ (x ▷ x))) (((s13 (x)).symm).symm))) ((hAx ((x ▷ (x ▷ x))) (x)).symm)))
  have s20 : ∀ x y : α, (x ▷ (y ▷ (x ▷ x))) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (Eq.trans (congrR ((x ▷ y)) (((s13 (x)).symm).symm)) ((hLD (x) (y) ((x ▷ (x ▷ x)))).symm)) (congrR (x) (congrR (y) ((s17 (x)).symm)))).symm)
  have s21 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s17 (x)).symm).symm) (Eq.trans ((congrR (x) (congrR (x) ((s13 (x)).symm))).symm) (Eq.trans ((congrR (x) ((s11 (x) (x) (x) ((x ▷ x))).symm)).symm) (Eq.trans (congrL (((x ▷ (x ▷ x)) ▷ (x ▷ (x ▷ (x ▷ x))))) (((s13 (x)).symm).symm)) ((s2 (x) ((x ▷ (x ▷ x)))).symm))))).symm)
  have s22 : ∀ x y : α, x = (((x ▷ y) ▷ x) ▷ y) := fun x y => ((Eq.trans ((congrL (y) (s20 (x) (y))).symm) (Eq.trans ((congrL (y) ((s11 (x) (y) (x) (x)).symm)).symm) (Eq.trans (congrL (y) ((s21 ((x ▷ (y ▷ x)))).symm)) ((hAx (x) (y)).symm)))).symm)
  exact fun x y => (s22 (x) (y))

theorem atomic_209_3 : Implies Eq209 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL (((x ▷ (x ▷ x)) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD ((x ▷ (x ▷ x))) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s8 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((hAx (x) (x) ((x ▷ (x ▷ x)))).symm)).symm) (Eq.trans (congrL (y) ((s2 ((x ▷ (x ▷ x)))).symm)) ((hAx (x) (x) (y)).symm))).symm)
  exact fun x y => (s8 (x) (y))

theorem atomic_210_202 : Implies Eq210 Eq202 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_211_25 : Implies Eq211 Eq25 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (((x ▷ y) ▷ (x ▷ y)) ▷ y) := fun x y => ((Eq.trans (congrL (y) ((hLD (x) (y) (y)).symm)) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((s3 (x) (x)).symm)).symm) (Eq.trans (((hLD (x) (((x ▷ x) ▷ (x ▷ x))) (x)).symm).symm) ((hAx (x) ((x ▷ x))).symm))).symm)
  have s14 : ∀ x y : α, x = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans (congrL (y) (congrR (x) (((s4 (y)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s14 (x) (y))

theorem atomic_212_3 : Implies Eq212 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL (((x ▷ (x ▷ x)) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD ((x ▷ (x ▷ x))) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s3 : ∀ x y z : α, x = (x ▷ (y ▷ z)) := fun x y z => ((Eq.trans ((congrR (x) (congrL (z) ((s2 (y)).symm))).symm) (Eq.trans (((hLD (x) ((y ▷ y)) (z)).symm).symm) ((hAx (x) (y) ((x ▷ z))).symm))).symm)
  have s4 : ∀ x y : α, x = (x ▷ y) := fun x y => (Eq.trans (Eq.trans (((s3 (x) (y) (x)).symm).symm) (Eq.trans (((hAx ((x ▷ (y ▷ x))) (x) (x)).symm).symm) (Eq.trans ((hAx ((x ▷ (y ▷ x))) (x) (x)).symm) (hLD (x) (y) (x))))) ((s3 ((x ▷ y)) (x) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_213_24 : Implies Eq213 Eq24 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e213_implies_e24 hAx

theorem atomic_214_160 : Implies Eq214 Eq160 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z w : α, x = ((x ▷ (y ▷ (z ▷ w))) ▷ (y ▷ z)) := fun x y z w => ((Eq.trans (congrL ((y ▷ z)) (congrR (x) (((hLD (y) (z) (w)).symm).symm))) ((hAx (x) ((y ▷ z)) ((y ▷ w))).symm)).symm)
  have s10 : ∀ x y : α, x = ((x ▷ y) ▷ y) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((hAx (y) (x) ((x ▷ x))).symm)).symm) (Eq.trans (congrL (((y ▷ (x ▷ (x ▷ x))) ▷ x)) (congrR (x) (((s3 (y) (x) (x) (x)).symm).symm))) ((s3 (x) ((y ▷ (x ▷ (x ▷ x)))) (x) (x)).symm))).symm)
  have s14 : ∀ x y z : α, (x ▷ y) = (x ▷ (y ▷ z)) := fun x y z => (Eq.trans (congrL (y) (((s10 (x) ((y ▷ z))).symm).symm)) ((hAx ((x ▷ (y ▷ z))) (y) (z)).symm))
  exact fun x y z => ((Eq.trans ((s14 ((x ▷ y)) (y) (z)).symm) ((s10 (x) (y)).symm)).symm)

theorem atomic_215_3 : Implies Eq215 Eq3 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) (x)).symm).symm) (Eq.trans (congrL (x) ((hLD (x) (y) (x)).symm)) ((hAx (x) (y) (x)).symm))).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_216_3 : Implies Eq216 Eq3 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) (x) (x)).symm).symm) (Eq.trans (congrL (x) ((hLD (x) (y) (x)).symm)) ((hAx (x) (y) (x) (x)).symm))).symm)
  exact fun x y => (s3 (x) (y))

theorem atomic_217_207 : Implies Eq217 Eq207 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, x = ((x ▷ (y ▷ x)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hLD (x) (y) (x)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  exact fun x y => (s4 (x) (y))

theorem atomic_218_13 : Implies Eq218 Eq13 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (y ▷ ((x ▷ x) ▷ (y ▷ y))) := fun x y => ((Eq.trans (congrL (((x ▷ x) ▷ (y ▷ y))) (((hAx (y) ((x ▷ x))).symm).symm)) ((hAx (x) (((x ▷ x) ▷ (y ▷ y)))).symm)).symm)
  have s16 : ∀ x : α, x = (x ▷ (x ▷ (x ▷ x))) := fun x => ((Eq.trans (congrR (x) (((hLD (x) (x) (x)).symm).symm)) ((s2 (x) (x)).symm)).symm)
  have s22 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (((s16 ((x ▷ x))).symm).symm) ((s2 (x) ((x ▷ x))).symm)).symm)
  have s23 : ∀ x y : α, x = ((y ▷ x) ▷ y) := fun x y => ((Eq.trans (congrL (y) (congrR (y) (((s22 (x)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  have s25 : ∀ x y : α, x = (y ▷ (x ▷ y)) := fun x y => (Eq.trans (((s23 (x) (y)).symm).symm) (Eq.trans (congrR ((y ▷ x)) (((s22 (y)).symm).symm)) ((hLD (y) (x) (y)).symm)))
  exact fun x y => (s25 (x) (y))

theorem atomic_219_1 : Implies Eq219 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL (((x ▷ (x ▷ x)) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD ((x ▷ (x ▷ x))) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s3 : ∀ x y z : α, x = (y ▷ (x ▷ z)) := fun x y z => ((Eq.trans ((congrR (y) (congrL (z) ((s2 (x)).symm))).symm) (Eq.trans (((hLD (y) ((x ▷ x)) (z)).symm).symm) ((hAx (x) (y) ((y ▷ z))).symm))).symm)
  have s4 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (((s3 (x) (y) (x)).symm).symm) (Eq.trans (((hAx ((y ▷ (x ▷ x))) (x) (x)).symm).symm) (Eq.trans ((hAx ((y ▷ (x ▷ x))) (x) (x)).symm) (hLD (y) (x) (x))))) ((s3 (y) ((y ▷ x)) (x)).symm))
  exact fun x y => (s4 (x) (y))

theorem atomic_220_22 : Implies Eq220 Eq22 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = (((y ▷ x) ▷ (y ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) ((hLD (y) (x) (y)).symm)) ((hAx (x) (y)).symm)).symm)
  have s4 : ∀ x y : α, (x ▷ y) = (x ▷ (((x ▷ y) ▷ x) ▷ y)) := fun x y => ((Eq.trans (((hLD (x) (((x ▷ y) ▷ x)) (y)).symm).symm) ((hAx ((x ▷ y)) (x)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = ((x ▷ (z ▷ (y ▷ z))) ▷ (x ▷ y)) := fun x y z => (Eq.trans (congrR (x) (((hAx (y) (z)).symm).symm)) (hLD (x) ((z ▷ (y ▷ z))) (y)))
  have s23 : ∀ x : α, (x ▷ (x ▷ x)) = (x ▷ (x ▷ (x ▷ x))) := fun x => ((Eq.trans (congrR (x) (congrL ((x ▷ x)) (((hAx (x) (x)).symm).symm))) ((s4 (x) ((x ▷ x))).symm)).symm)
  have s28 : ∀ x : α, (x ▷ (x ▷ x)) = ((x ▷ x) ▷ (x ▷ x)) := fun x => (Eq.trans (((s23 (x)).symm).symm) (Eq.trans ((s23 (x)).symm) (hLD (x) (x) (x))))
  have s35 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((s28 (x)).symm).symm) (Eq.trans ((congrL ((x ▷ x)) ((s6 (x) (x) (x)).symm)).symm) (Eq.trans (congrL ((x ▷ x)) (congrL ((x ▷ x)) ((s23 (x)).symm))) ((s3 ((x ▷ x)) (x)).symm)))).symm)
  have s37 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrL (x) (((s35 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  exact fun x => (s37 (x))

theorem atomic_221_117 : Implies Eq221 Eq117 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrR (x) (((hAx (y) (x)).symm).symm))) ((hAx ((x ▷ (y ▷ x))) (x)).symm)).symm)
  have s13 : ∀ x y : α, x = (y ▷ ((x ▷ y) ▷ y)) := fun x y => ((Eq.trans (((s2 (y) ((x ▷ y))).symm).symm) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s13 (x) (y))

theorem atomic_222_1 : Implies Eq222 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL (((x ▷ (x ▷ x)) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD ((x ▷ (x ▷ x))) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s8 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((hAx (x) (x) ((x ▷ (x ▷ x)))).symm)).symm) (Eq.trans (congrL (y) ((s2 ((x ▷ (x ▷ x)))).symm)) ((hAx (x) (x) (y)).symm))).symm)
  have s9 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s8 (x) ((y ▷ x))).symm).symm) (Eq.trans (((s2 ((x ▷ (y ▷ x)))).symm).symm) ((hAx (y) (x) ((x ▷ (y ▷ x)))).symm)))
  exact fun x y => (s9 (x) (y))

theorem atomic_223_24 : Implies Eq223 Eq24 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e223_implies_e24 hAx

theorem atomic_223_30 : Implies Eq223 Eq30 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e223_implies_e30 hLD hAx

theorem atomic_223_311 : Implies Eq223 Eq311 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e223_implies_e311 hLD hAx

theorem atomic_224_1 : Implies Eq224 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (((hAx ((x ▷ y)) (x) ((x ▷ x))).symm).symm) (Eq.trans (congrL (x) (congrR (x) ((hLD (x) (y) (x)).symm))) ((hAx (x) (x) ((y ▷ x))).symm))).symm)
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (Eq.trans (((s2 (x) (((y ▷ (x ▷ x)) ▷ x))).symm).symm) (Eq.trans (congrL (((y ▷ (x ▷ x)) ▷ x)) (((hAx (x) (y) (x)).symm).symm)) ((hLD ((y ▷ (x ▷ x))) (y) (x)).symm))) ((s2 ((y ▷ (x ▷ x))) ((y ▷ x))).symm)) ((s2 (y) ((x ▷ x))).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_225_1 : Implies Eq225 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x)).symm).symm) (Eq.trans (congrL (x) ((hLD (x) (y) (x)).symm)) ((hAx (y) (x) (x)).symm)))
  exact fun x y => (s2 (x) (y))

theorem atomic_226_1 : Implies Eq226 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) ((x ▷ y)) (x) (x)).symm).symm) (Eq.trans (congrL (x) ((hLD (x) (y) (x)).symm)) ((hAx (y) (x) (x) (x)).symm)))
  exact fun x y => (s3 (x) (y))

theorem atomic_227_2 : Implies Eq227 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrL (x) ((hAx (x) (x)).symm)).symm) (Eq.trans (congrL (x) (congrR ((x ▷ (x ▷ x))) (((hAx (x) (x)).symm).symm))) ((hAx (x) ((x ▷ (x ▷ x)))).symm))).symm)
  exact fun x => (s2 (x))

theorem atomic_228_72 : Implies Eq228 Eq72 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z : α, (x ▷ y) = ((x ▷ (z ▷ (z ▷ y))) ▷ (x ▷ z)) := fun x y z => (Eq.trans (congrR (x) (((hAx (y) (z)).symm).symm)) (hLD (x) ((z ▷ (z ▷ y))) (z)))
  have s9 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s13 : ∀ x y z : α, ((x ▷ (x ▷ y)) ▷ z) = ((x ▷ (x ▷ (y ▷ z))) ▷ y) := fun x y z => ((Eq.trans ((congrL (y) ((s9 (x) (x) (y) (z)).symm)).symm) (Eq.trans (congrR (((x ▷ (x ▷ y)) ▷ (x ▷ (x ▷ z)))) (((hAx (y) (x)).symm).symm)) ((s4 ((x ▷ (x ▷ y))) (z) (x)).symm))).symm)
  have s15 : ∀ x y : α, (x ▷ y) = ((x ▷ (x ▷ x)) ▷ y) := fun x y => ((Eq.trans (((s13 (x) (x) (y)).symm).symm) ((hAx ((x ▷ y)) (x)).symm)).symm)
  have s19 : ∀ x y : α, x = (y ▷ (y ▷ (x ▷ y))) := fun x y => ((Eq.trans (((s9 (y) (y) (x) (y)).symm).symm) (Eq.trans ((congrL ((y ▷ (y ▷ y))) (congrR (y) ((s15 (y) (x)).symm))).symm) (Eq.trans (congrL ((y ▷ (y ▷ y))) (((s15 (y) (((y ▷ (y ▷ y)) ▷ x))).symm).symm)) ((hAx (x) ((y ▷ (y ▷ y)))).symm)))).symm)
  exact fun x y => (s19 (x) (y))

theorem atomic_229_1 : Implies Eq229 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((congrL (((x ▷ (x ▷ x)) ▷ x)) ((hAx (x) (x) (x)).symm)).symm) (Eq.trans ((hLD ((x ▷ (x ▷ x))) (x) (x)).symm) ((hAx (x) (x) ((x ▷ x))).symm)))).symm)
  have s8 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans ((congrL (y) ((hAx (x) (x) ((x ▷ (x ▷ x)))).symm)).symm) (Eq.trans (congrL (y) ((s2 ((x ▷ (x ▷ x)))).symm)) ((hAx (x) (x) (y)).symm))).symm)
  have s9 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s8 (x) ((x ▷ y))).symm).symm) (Eq.trans (((s2 ((x ▷ (x ▷ y)))).symm).symm) ((hAx (y) (x) ((x ▷ (x ▷ y)))).symm)))
  exact fun x y => (s9 (x) (y))

theorem atomic_230_202 : Implies Eq230 Eq202 := by
  intro α _ hLD hAx
  exact fun x => (hAx (x) (x))

theorem atomic_231_1 : Implies Eq231 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_232_1 : Implies Eq232 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_233_4 : Implies Eq233 Eq4 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e233_implies_e4 hAx

theorem atomic_234_1 : Implies Eq234 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_235_1 : Implies Eq235 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_236_1 : Implies Eq236 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_237_27 : Implies Eq237 Eq27 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ x) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrR (y) (((hAx (x) (x) (x)).symm).symm))) ((hAx (x) (y) ((x ▷ (x ▷ x)))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_237_227 : Implies Eq237 Eq227 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (y) (y))

theorem atomic_238_1 : Implies Eq238 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y z : α, (x ▷ y) = (z ▷ y) := fun x y z => (Eq.trans (((hAx ((x ▷ y)) (x) (z)).symm).symm) (Eq.trans (congrL (x) (congrR (x) (((hLD (z) (x) (y)).symm).symm))) ((hAx ((z ▷ y)) (x) ((z ▷ x))).symm)))
  have s8 : ∀ x y z : α, x = (y ▷ z) := fun x y z => ((Eq.trans ((s3 ((z ▷ (x ▷ x))) (z) (y)).symm) ((hAx (x) (z) (x)).symm)).symm)
  have s11 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s8 (x) ((x ▷ (x ▷ y))) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s11 (x) (y))

theorem atomic_239_1 : Implies Eq239 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y z w : α, x = ((y ▷ z) ▷ (w ▷ (x ▷ z))) := fun x y z w => ((Eq.trans (congrL ((w ▷ (x ▷ z))) (congrR (y) (((hAx (z) (w) (x)).symm).symm))) ((hAx (x) (y) ((w ▷ (x ▷ z)))).symm)).symm)
  have s9 : ∀ x y : α, x = y := fun x y => (Eq.trans (((s2 (x) (x) (x) (y)).symm).symm) (Eq.trans (congrR ((x ▷ x)) (((hLD (y) (x) (x)).symm).symm)) ((s2 (y) (x) (x) ((y ▷ x))).symm)))
  exact fun x y => (s9 (x) (y))

theorem atomic_240_1 : Implies Eq240 Eq1 := by
  intro α _ hLD hAx
  have s6 : ∀ x y z w : α, x = (y ▷ (z ▷ (x ▷ w))) := fun x y z w => ((Eq.trans (Eq.trans (congrR (y) (((hLD (z) (x) (w)).symm).symm)) (hLD (y) ((z ▷ x)) ((z ▷ w)))) ((hAx (x) (y) (z) ((y ▷ (z ▷ w)))).symm)).symm)
  have s7 : ∀ x y : α, x = y := fun x y => (Eq.trans (Eq.trans (((s6 (x) (((y ▷ x) ▷ x)) (y) (x)).symm).symm) (Eq.trans (congrR (((y ▷ x) ▷ x)) (((hLD (y) (x) (x)).symm).symm)) ((hLD ((y ▷ x)) (x) ((y ▷ x))).symm))) ((s6 (y) ((y ▷ x)) (x) (x)).symm))
  exact fun x y => (s7 (x) (y))

theorem atomic_241_30 : Implies Eq241 Eq30 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = ((y ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrR (y) (((hAx (y) (x) (x)).symm).symm))) ((hAx (x) (y) ((x ▷ (x ▷ x)))).symm)).symm)
  exact fun x y => (s2 (x) (y))

theorem atomic_242_1 : Implies Eq242 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_243_1 : Implies Eq243 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_244_1 : Implies Eq244 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_245_30 : Implies Eq245 Eq30 := by
  intro α _ hLD hAx
  exact SelfDistributive.HardEdges.e245_implies_e30 hAx

theorem atomic_246_1 : Implies Eq246 Eq1 := by
  intro α _ hLD hAx
  have s3 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s3 (x) (y))

theorem atomic_247_1 : Implies Eq247 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_248_1 : Implies Eq248 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_249_4 : Implies Eq249 Eq4 := by
  intro α _ hLD hAx
  have s4 : ∀ x y z w : α, (x ▷ (y ▷ z)) = (x ▷ (y ▷ (w ▷ z))) := fun x y z w => ((Eq.trans (Eq.trans (congrR (x) (((hLD (y) (w) (z)).symm).symm)) (hLD (x) ((y ▷ w)) ((y ▷ z)))) ((hAx ((x ▷ (y ▷ z))) (x) (y) (w)).symm)).symm)
  have s6 : ∀ x y z : α, (x ▷ y) = (x ▷ (z ▷ y)) := fun x y z => ((Eq.trans (((hAx ((x ▷ (z ▷ y))) (x) (x) (x)).symm).symm) (Eq.trans ((s4 ((x ▷ (x ▷ x))) (x) (y) (z)).symm) ((hAx ((x ▷ y)) (x) (x) (x)).symm))).symm)
  have s7 : ∀ x y : α, x = (y ▷ x) := fun x y => ((Eq.trans (((hAx ((y ▷ x)) (x) (x) (x)).symm).symm) (Eq.trans ((s6 ((x ▷ (x ▷ x))) (x) (y)).symm) ((hAx (x) (x) (x) (x)).symm))).symm)
  exact fun x y => (s7 (x) (y))

theorem atomic_250_1 : Implies Eq250 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_251_1 : Implies Eq251 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_252_1 : Implies Eq252 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x) (x)).symm).symm) ((hAx (y) (x) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_253_1 : Implies Eq253 Eq1 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans (hAx (x) (x) (x) (x) (x)) ((hAx (y) (x) (x) (x) (x)).symm))

theorem atomic_254_2 : Implies Eq254 Eq2 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, (x ▷ y) = ((x ▷ ((y ▷ y) ▷ y)) ▷ (x ▷ y)) := fun x y => (Eq.trans (congrR (x) (((hAx (y)).symm).symm)) (hLD (x) (((y ▷ y) ▷ y)) (y)))
  have s3 : ∀ x y : α, (x ▷ (((x ▷ x) ▷ x) ▷ y)) = (((x ▷ x) ▷ x) ▷ (x ▷ y)) := fun x y => (Eq.trans (congrL ((((x ▷ x) ▷ x) ▷ y)) (((hAx (x)).symm).symm)) ((hLD (((x ▷ x) ▷ x)) (x) (y)).symm))
  have s7 : ∀ x y z w : α, (x ▷ (y ▷ (z ▷ w))) = ((x ▷ (y ▷ z)) ▷ (x ▷ (y ▷ w))) := fun x y z w => (Eq.trans (congrR (x) (((hLD (y) (z) (w)).symm).symm)) (hLD (x) ((y ▷ z)) ((y ▷ w))))
  have s8 : ∀ x y z w : α, ((x ▷ y) ▷ (z ▷ (x ▷ w))) = (((x ▷ y) ▷ z) ▷ (x ▷ (y ▷ w))) := fun x y z w => ((Eq.trans (congrR (((x ▷ y) ▷ z)) (((hLD (x) (y) (w)).symm).symm)) ((hLD ((x ▷ y)) (z) ((x ▷ w))).symm)).symm)
  have s9 : ∀ x : α, (x ▷ x) = (((x ▷ x) ▷ x) ▷ (x ▷ x)) := fun x => (Eq.trans (congrR (x) (((hAx (x)).symm).symm)) (s3 (x) (x)))
  have s12 : ∀ x y : α, (x ▷ (y ▷ y)) = ((x ▷ y) ▷ (x ▷ y)) := fun x y => (Eq.trans ((congrR (x) ((s9 (y)).symm)).symm) (Eq.trans (congrR (x) ((s9 (y)).symm)) (hLD (x) (y) (y))))
  have s13 : ∀ x y : α, (x ▷ (x ▷ y)) = ((x ▷ x) ▷ (x ▷ y)) := fun x y => ((Eq.trans ((congrL ((x ▷ y)) ((s9 (x)).symm)).symm) (Eq.trans (congrL ((x ▷ y)) ((s9 (x)).symm)) ((hLD (x) (x) (y)).symm))).symm)
  have s14 : ∀ x y : α, (x ▷ (y ▷ x)) = ((x ▷ y) ▷ (x ▷ x)) := fun x y => ((Eq.trans ((congrR ((x ▷ y)) ((s9 (x)).symm)).symm) (Eq.trans (congrR ((x ▷ y)) ((s9 (x)).symm)) ((hLD (x) (y) (x)).symm))).symm)
  have s17 : ∀ x : α, (x ▷ (x ▷ x)) = (x ▷ (x ▷ (x ▷ x))) := fun x => (Eq.trans (Eq.trans (Eq.trans (congrR (x) (((s9 (x)).symm).symm)) (s3 (x) ((x ▷ x)))) ((s8 (x) (x) (x) (x)).symm)) ((s13 (x) ((x ▷ x))).symm))
  have s34 : ∀ x y z : α, (x ▷ ((y ▷ z) ▷ x)) = (((x ▷ y) ▷ (x ▷ z)) ▷ (x ▷ x)) := fun x y z => ((Eq.trans (congrL ((x ▷ x)) ((hLD (x) (y) (z)).symm)) ((s14 (x) ((y ▷ z))).symm)).symm)
  have s36 : ∀ x : α, x = ((x ▷ (x ▷ x)) ▷ x) := fun x => ((Eq.trans (Eq.trans (Eq.trans ((congrL (x) ((s12 (x) (x)).symm)).symm) (Eq.trans ((congrL (x) ((s12 ((x ▷ x)) (x)).symm)).symm) (Eq.trans (congrR ((((x ▷ x) ▷ x) ▷ ((x ▷ x) ▷ x))) (((hAx (x)).symm).symm)) ((s13 (((x ▷ x) ▷ x)) (x)).symm)))) (congrR (((x ▷ x) ▷ x)) ((hAx (x)).symm))) ((hAx (x)).symm)).symm)
  have s41 : ∀ x y z : α, (x ▷ (x ▷ (y ▷ z))) = (x ▷ ((x ▷ y) ▷ (x ▷ z))) := fun x y z => ((Eq.trans (Eq.trans (congrR (x) ((hLD (x) (y) (z)).symm)) (s13 (x) ((y ▷ z)))) ((s13 (x) ((y ▷ z))).symm)).symm)
  have s43 : ∀ x : α, (x ▷ x) = (x ▷ ((x ▷ x) ▷ x)) := fun x => ((Eq.trans (Eq.trans (Eq.trans (((s34 (x) (x) (x)).symm).symm) (Eq.trans ((congrL ((x ▷ x)) ((s12 ((x ▷ x)) (x)).symm)).symm) (Eq.trans (congrR ((((x ▷ x) ▷ x) ▷ ((x ▷ x) ▷ x))) (((s9 (x)).symm).symm)) ((s13 (((x ▷ x) ▷ x)) ((x ▷ x))).symm)))) (congrR (((x ▷ x) ▷ x)) ((s9 (x)).symm))) ((s9 (x)).symm)).symm)
  have s50 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (((s17 (x)).symm).symm) (Eq.trans (((s41 (x) (x) (x)).symm).symm) (Eq.trans (((s7 (x) ((x ▷ x)) (x) (x)).symm).symm) (Eq.trans (congrR ((x ▷ ((x ▷ x) ▷ x))) ((s43 (x)).symm)) ((s2 (x) (x)).symm))))).symm)
  have s51 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrL (x) ((s36 (x)).symm)).symm) (Eq.trans (congrL (x) (congrL (x) ((s50 (x)).symm))) ((hAx (x)).symm))).symm)
  exact fun x => (s51 (x))

theorem atomic_255_3 : Implies Eq255 Eq3 := by
  intro α _ hLD hAx
  have s3 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans ((congrR (x) ((hAx (x) (x)).symm)).symm) (Eq.trans ((congrL ((((x ▷ x) ▷ x) ▷ x)) ((hAx (x) (x)).symm)).symm) (Eq.trans ((hLD (((x ▷ x) ▷ x)) (x) (x)).symm) ((hAx (x) ((x ▷ x))).symm)))).symm)
  have s5 : ∀ x y z : α, (x ▷ y) = ((x ▷ y) ▷ z) := fun x y z => ((Eq.trans ((congrL (z) ((s3 ((x ▷ y))).symm)).symm) (Eq.trans ((congrL (z) (congrL ((x ▷ y)) (congrR (x) ((s3 (y)).symm)))).symm) (Eq.trans (congrL (z) (congrL ((x ▷ y)) (((hLD (x) (y) (y)).symm).symm))) ((hAx ((x ▷ y)) (z)).symm)))).symm)
  have s7 : ∀ x y : α, x = (x ▷ y) := fun x y => ((Eq.trans (Eq.trans (congrL (y) (((hAx (x) (x)).symm).symm)) ((s5 (((x ▷ x) ▷ x)) (x) (y)).symm)) ((hAx (x) (x)).symm)).symm)
  exact fun x y => (s7 (x) (y))

theorem atomic_256_9 : Implies Eq256 Eq9 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hLD (x) (x) (y)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s24 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrL (x) (((s2 (x)).symm).symm)) ((s3 (x) (x)).symm)).symm)
  have s26 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s24 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  have s27 : ∀ x y : α, x = (x ▷ (y ▷ x)) := fun x y => (Eq.trans (Eq.trans (((hAx (x) (y)).symm).symm) (Eq.trans (congrR (((x ▷ x) ▷ y)) (((s24 (x)).symm).symm)) ((hLD ((x ▷ x)) (y) (x)).symm))) (congrL ((y ▷ x)) ((s26 (x)).symm)))
  exact fun x y => (s27 (x) (y))

theorem atomic_256_24 : Implies Eq256 Eq24 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, (x ▷ x) = (x ▷ (x ▷ x)) := fun x => ((Eq.trans (congrL ((x ▷ x)) (((hAx (x) ((x ▷ x))).symm).symm)) ((hAx ((x ▷ x)) (x)).symm)).symm)
  have s3 : ∀ x y : α, x = ((x ▷ (x ▷ y)) ▷ x) := fun x y => ((Eq.trans (congrL (x) (((hLD (x) (x) (y)).symm).symm)) ((hAx (x) ((x ▷ y))).symm)).symm)
  have s24 : ∀ x : α, x = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrL (x) (((s2 (x)).symm).symm)) ((s3 (x) (x)).symm)).symm)
  have s26 : ∀ x : α, x = (x ▷ x) := fun x => ((Eq.trans (congrL (x) (((s24 (x)).symm).symm)) ((hAx (x) (x)).symm)).symm)
  have s28 : ∀ x y : α, x = ((x ▷ y) ▷ x) := fun x y => ((Eq.trans (congrL (x) (congrL (y) (((s26 (x)).symm).symm))) ((hAx (x) (y)).symm)).symm)
  exact fun x y => (s28 (x) (y))

end

end SelfDistributive.AtomicEdges
