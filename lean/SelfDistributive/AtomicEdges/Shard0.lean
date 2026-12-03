module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.HardEdges
public import SelfDistributive.FiniteZeropotent

/-! # Atomic Chiral LD Implication Proofs — Shard 0 (214 theorems) -/

namespace SelfDistributive.AtomicEdges

open SelfDistributive SelfDistributive.Equations

@[expose] public section

theorem atomic_1_3 : Implies Eq1 Eq3 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((x ▷ y)))

theorem atomic_1_4 : Implies Eq1 Eq4 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ x)))

theorem atomic_1_5 : Implies Eq1 Eq5 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ y)))

theorem atomic_1_6 : Implies Eq1 Eq6 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_1_13 : Implies Eq1 Eq13 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ (x ▷ y))))

theorem atomic_1_14 : Implies Eq1 Eq14 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (x ▷ z))))

theorem atomic_1_16 : Implies Eq1 Eq16 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ (y ▷ y))))

theorem atomic_1_17 : Implies Eq1 Eq17 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (y ▷ z))))

theorem atomic_1_19 : Implies Eq1 Eq19 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ y))))

theorem atomic_1_20 : Implies Eq1 Eq20 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ z))))

theorem atomic_1_21 : Implies Eq1 Eq21 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ w))))

theorem atomic_1_29 : Implies Eq1 Eq29 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ x) ▷ z)))

theorem atomic_1_31 : Implies Eq1 Eq31 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (((y ▷ y) ▷ y)))

theorem atomic_1_32 : Implies Eq1 Eq32 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ y) ▷ z)))

theorem atomic_1_34 : Implies Eq1 Eq34 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ y)))

theorem atomic_1_35 : Implies Eq1 Eq35 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ z)))

theorem atomic_1_36 : Implies Eq1 Eq36 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ w)))

theorem atomic_1_40 : Implies Eq1 Eq40 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx ((x ▷ x)) ((y ▷ z)))

theorem atomic_1_62 : Implies Eq1 Eq62 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ (x ▷ (x ▷ y)))))

theorem atomic_1_63 : Implies Eq1 Eq63 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (x ▷ (x ▷ z)))))

theorem atomic_1_66 : Implies Eq1 Eq66 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (x ▷ (y ▷ z)))))

theorem atomic_1_68 : Implies Eq1 Eq68 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (x ▷ (z ▷ y)))))

theorem atomic_1_69 : Implies Eq1 Eq69 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (x ▷ (z ▷ z)))))

theorem atomic_1_70 : Implies Eq1 Eq70 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (x ▷ (z ▷ w)))))

theorem atomic_1_72 : Implies Eq1 Eq72 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ (y ▷ (x ▷ y)))))

theorem atomic_1_73 : Implies Eq1 Eq73 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (y ▷ (x ▷ z)))))

theorem atomic_1_75 : Implies Eq1 Eq75 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ (y ▷ (y ▷ y)))))

theorem atomic_1_76 : Implies Eq1 Eq76 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (y ▷ (y ▷ z)))))

theorem atomic_1_78 : Implies Eq1 Eq78 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (y ▷ (z ▷ y)))))

theorem atomic_1_79 : Implies Eq1 Eq79 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (y ▷ (z ▷ z)))))

theorem atomic_1_80 : Implies Eq1 Eq80 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (y ▷ (z ▷ w)))))

theorem atomic_1_82 : Implies Eq1 Eq82 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ (x ▷ y)))))

theorem atomic_1_83 : Implies Eq1 Eq83 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ (x ▷ z)))))

theorem atomic_1_84 : Implies Eq1 Eq84 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ (x ▷ w)))))

theorem atomic_1_86 : Implies Eq1 Eq86 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ (y ▷ y)))))

theorem atomic_1_87 : Implies Eq1 Eq87 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ (y ▷ z)))))

theorem atomic_1_88 : Implies Eq1 Eq88 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ (y ▷ w)))))

theorem atomic_1_90 : Implies Eq1 Eq90 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ (z ▷ y)))))

theorem atomic_1_91 : Implies Eq1 Eq91 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ (z ▷ z)))))

theorem atomic_1_92 : Implies Eq1 Eq92 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ (z ▷ w)))))

theorem atomic_1_94 : Implies Eq1 Eq94 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ (w ▷ y)))))

theorem atomic_1_95 : Implies Eq1 Eq95 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ (w ▷ z)))))

theorem atomic_1_96 : Implies Eq1 Eq96 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ (w ▷ w)))))

theorem atomic_1_97 : Implies Eq1 Eq97 := by
  intro α _ hLD hAx
  exact fun x y z w u => (hAx (x) ((y ▷ (z ▷ (w ▷ u)))))

theorem atomic_1_115 : Implies Eq1 Eq115 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((x ▷ x) ▷ z))))

theorem atomic_1_117 : Implies Eq1 Eq117 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ ((x ▷ y) ▷ y))))

theorem atomic_1_118 : Implies Eq1 Eq118 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((x ▷ y) ▷ z))))

theorem atomic_1_120 : Implies Eq1 Eq120 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((x ▷ z) ▷ y))))

theorem atomic_1_121 : Implies Eq1 Eq121 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((x ▷ z) ▷ z))))

theorem atomic_1_122 : Implies Eq1 Eq122 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ ((x ▷ z) ▷ w))))

theorem atomic_1_125 : Implies Eq1 Eq125 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((y ▷ x) ▷ z))))

theorem atomic_1_127 : Implies Eq1 Eq127 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ ((y ▷ y) ▷ y))))

theorem atomic_1_128 : Implies Eq1 Eq128 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((y ▷ y) ▷ z))))

theorem atomic_1_130 : Implies Eq1 Eq130 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((y ▷ z) ▷ y))))

theorem atomic_1_131 : Implies Eq1 Eq131 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((y ▷ z) ▷ z))))

theorem atomic_1_132 : Implies Eq1 Eq132 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ ((y ▷ z) ▷ w))))

theorem atomic_1_134 : Implies Eq1 Eq134 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((z ▷ x) ▷ y))))

theorem atomic_1_135 : Implies Eq1 Eq135 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((z ▷ x) ▷ z))))

theorem atomic_1_136 : Implies Eq1 Eq136 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ ((z ▷ x) ▷ w))))

theorem atomic_1_138 : Implies Eq1 Eq138 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((z ▷ y) ▷ y))))

theorem atomic_1_139 : Implies Eq1 Eq139 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((z ▷ y) ▷ z))))

theorem atomic_1_140 : Implies Eq1 Eq140 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ ((z ▷ y) ▷ w))))

theorem atomic_1_142 : Implies Eq1 Eq142 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((z ▷ z) ▷ y))))

theorem atomic_1_143 : Implies Eq1 Eq143 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ ((z ▷ z) ▷ z))))

theorem atomic_1_144 : Implies Eq1 Eq144 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ ((z ▷ z) ▷ w))))

theorem atomic_1_146 : Implies Eq1 Eq146 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ ((z ▷ w) ▷ y))))

theorem atomic_1_147 : Implies Eq1 Eq147 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ ((z ▷ w) ▷ z))))

theorem atomic_1_148 : Implies Eq1 Eq148 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ ((z ▷ w) ▷ w))))

theorem atomic_1_149 : Implies Eq1 Eq149 := by
  intro α _ hLD hAx
  exact fun x y z w u => (hAx (x) ((y ▷ ((z ▷ w) ▷ u))))

theorem atomic_1_166 : Implies Eq1 Eq166 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (((y ▷ x) ▷ (x ▷ y))))

theorem atomic_1_167 : Implies Eq1 Eq167 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ x) ▷ (x ▷ z))))

theorem atomic_1_170 : Implies Eq1 Eq170 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ x) ▷ (y ▷ z))))

theorem atomic_1_172 : Implies Eq1 Eq172 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ x) ▷ (z ▷ y))))

theorem atomic_1_173 : Implies Eq1 Eq173 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ x) ▷ (z ▷ z))))

theorem atomic_1_174 : Implies Eq1 Eq174 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ x) ▷ (z ▷ w))))

theorem atomic_1_177 : Implies Eq1 Eq177 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ y) ▷ (x ▷ z))))

theorem atomic_1_179 : Implies Eq1 Eq179 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (((y ▷ y) ▷ (y ▷ y))))

theorem atomic_1_180 : Implies Eq1 Eq180 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ y) ▷ (y ▷ z))))

theorem atomic_1_182 : Implies Eq1 Eq182 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ y) ▷ (z ▷ y))))

theorem atomic_1_183 : Implies Eq1 Eq183 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ y) ▷ (z ▷ z))))

theorem atomic_1_184 : Implies Eq1 Eq184 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ y) ▷ (z ▷ w))))

theorem atomic_1_186 : Implies Eq1 Eq186 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ (x ▷ y))))

theorem atomic_1_187 : Implies Eq1 Eq187 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ (x ▷ z))))

theorem atomic_1_188 : Implies Eq1 Eq188 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ (x ▷ w))))

theorem atomic_1_190 : Implies Eq1 Eq190 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ (y ▷ y))))

theorem atomic_1_191 : Implies Eq1 Eq191 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ (y ▷ z))))

theorem atomic_1_192 : Implies Eq1 Eq192 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ (y ▷ w))))

theorem atomic_1_194 : Implies Eq1 Eq194 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ (z ▷ y))))

theorem atomic_1_195 : Implies Eq1 Eq195 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ (z ▷ z))))

theorem atomic_1_196 : Implies Eq1 Eq196 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ (z ▷ w))))

theorem atomic_1_198 : Implies Eq1 Eq198 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ (w ▷ y))))

theorem atomic_1_199 : Implies Eq1 Eq199 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ (w ▷ z))))

theorem atomic_1_200 : Implies Eq1 Eq200 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ (w ▷ w))))

theorem atomic_1_201 : Implies Eq1 Eq201 := by
  intro α _ hLD hAx
  exact fun x y z w u => (hAx (x) (((y ▷ z) ▷ (w ▷ u))))

theorem atomic_1_219 : Implies Eq1 Eq219 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (x ▷ x)) ▷ z)))

theorem atomic_1_222 : Implies Eq1 Eq222 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (x ▷ y)) ▷ z)))

theorem atomic_1_224 : Implies Eq1 Eq224 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (x ▷ z)) ▷ y)))

theorem atomic_1_225 : Implies Eq1 Eq225 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (x ▷ z)) ▷ z)))

theorem atomic_1_226 : Implies Eq1 Eq226 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ (x ▷ z)) ▷ w)))

theorem atomic_1_229 : Implies Eq1 Eq229 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (y ▷ x)) ▷ z)))

theorem atomic_1_231 : Implies Eq1 Eq231 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (((y ▷ (y ▷ y)) ▷ y)))

theorem atomic_1_232 : Implies Eq1 Eq232 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (y ▷ y)) ▷ z)))

theorem atomic_1_234 : Implies Eq1 Eq234 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (y ▷ z)) ▷ y)))

theorem atomic_1_235 : Implies Eq1 Eq235 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (y ▷ z)) ▷ z)))

theorem atomic_1_236 : Implies Eq1 Eq236 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ (y ▷ z)) ▷ w)))

theorem atomic_1_238 : Implies Eq1 Eq238 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (z ▷ x)) ▷ y)))

theorem atomic_1_239 : Implies Eq1 Eq239 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (z ▷ x)) ▷ z)))

theorem atomic_1_240 : Implies Eq1 Eq240 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ (z ▷ x)) ▷ w)))

theorem atomic_1_242 : Implies Eq1 Eq242 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (z ▷ y)) ▷ y)))

theorem atomic_1_243 : Implies Eq1 Eq243 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (z ▷ y)) ▷ z)))

theorem atomic_1_244 : Implies Eq1 Eq244 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ (z ▷ y)) ▷ w)))

theorem atomic_1_246 : Implies Eq1 Eq246 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (z ▷ z)) ▷ y)))

theorem atomic_1_247 : Implies Eq1 Eq247 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ (z ▷ z)) ▷ z)))

theorem atomic_1_248 : Implies Eq1 Eq248 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ (z ▷ z)) ▷ w)))

theorem atomic_1_250 : Implies Eq1 Eq250 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ (z ▷ w)) ▷ y)))

theorem atomic_1_251 : Implies Eq1 Eq251 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ (z ▷ w)) ▷ z)))

theorem atomic_1_252 : Implies Eq1 Eq252 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ (z ▷ w)) ▷ w)))

theorem atomic_1_253 : Implies Eq1 Eq253 := by
  intro α _ hLD hAx
  exact fun x y z w u => (hAx (x) (((y ▷ (z ▷ w)) ▷ u)))

theorem atomic_1_270 : Implies Eq1 Eq270 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((((y ▷ x) ▷ x) ▷ y)))

theorem atomic_1_271 : Implies Eq1 Eq271 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ x) ▷ x) ▷ z)))

theorem atomic_1_274 : Implies Eq1 Eq274 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ x) ▷ y) ▷ z)))

theorem atomic_1_276 : Implies Eq1 Eq276 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ x) ▷ z) ▷ y)))

theorem atomic_1_277 : Implies Eq1 Eq277 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ x) ▷ z) ▷ z)))

theorem atomic_1_278 : Implies Eq1 Eq278 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((((y ▷ x) ▷ z) ▷ w)))

theorem atomic_1_281 : Implies Eq1 Eq281 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ y) ▷ x) ▷ z)))

theorem atomic_1_283 : Implies Eq1 Eq283 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((((y ▷ y) ▷ y) ▷ y)))

theorem atomic_1_284 : Implies Eq1 Eq284 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ y) ▷ y) ▷ z)))

theorem atomic_1_286 : Implies Eq1 Eq286 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ y) ▷ z) ▷ y)))

theorem atomic_1_287 : Implies Eq1 Eq287 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ y) ▷ z) ▷ z)))

theorem atomic_1_288 : Implies Eq1 Eq288 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((((y ▷ y) ▷ z) ▷ w)))

theorem atomic_1_290 : Implies Eq1 Eq290 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ z) ▷ x) ▷ y)))

theorem atomic_1_291 : Implies Eq1 Eq291 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ z) ▷ x) ▷ z)))

theorem atomic_1_292 : Implies Eq1 Eq292 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((((y ▷ z) ▷ x) ▷ w)))

theorem atomic_1_294 : Implies Eq1 Eq294 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ z) ▷ y) ▷ y)))

theorem atomic_1_295 : Implies Eq1 Eq295 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ z) ▷ y) ▷ z)))

theorem atomic_1_296 : Implies Eq1 Eq296 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((((y ▷ z) ▷ y) ▷ w)))

theorem atomic_1_298 : Implies Eq1 Eq298 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ z) ▷ z) ▷ y)))

theorem atomic_1_299 : Implies Eq1 Eq299 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((((y ▷ z) ▷ z) ▷ z)))

theorem atomic_1_300 : Implies Eq1 Eq300 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((((y ▷ z) ▷ z) ▷ w)))

theorem atomic_1_302 : Implies Eq1 Eq302 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((((y ▷ z) ▷ w) ▷ y)))

theorem atomic_1_303 : Implies Eq1 Eq303 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((((y ▷ z) ▷ w) ▷ z)))

theorem atomic_1_304 : Implies Eq1 Eq304 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((((y ▷ z) ▷ w) ▷ w)))

theorem atomic_1_305 : Implies Eq1 Eq305 := by
  intro α _ hLD hAx
  exact fun x y z w u => (hAx (x) ((((y ▷ z) ▷ w) ▷ u)))

theorem atomic_2_7 : Implies Eq2 Eq7 := by
  intro α _ hLD hAx
  exact fun x => ((Eq.trans (congrR (x) ((hAx (x)).symm)) ((hAx (x)).symm)).symm)

theorem atomic_2_22 : Implies Eq2 Eq22 := by
  intro α _ hLD hAx
  exact fun x => ((Eq.trans (congrL (x) ((hAx (x)).symm)) ((hAx (x)).symm)).symm)

theorem atomic_2_46 : Implies Eq2 Eq46 := by
  intro α _ hLD hAx
  exact fun x => ((Eq.trans (Eq.trans (congrR (x) (congrR (x) ((hAx (x)).symm))) (congrR (x) ((hAx (x)).symm))) ((hAx (x)).symm)).symm)

theorem atomic_2_254 : Implies Eq2 Eq254 := by
  intro α _ hLD hAx
  exact fun x => ((Eq.trans (Eq.trans (congrL (x) (congrL (x) ((hAx (x)).symm))) (congrL (x) ((hAx (x)).symm))) ((hAx (x)).symm)).symm)

theorem atomic_2_325 : Implies Eq2 Eq325 := by
  intro α _ hLD hAx
  exact fun x y => ((congrR (x) ((hAx (y)).symm)).symm)

theorem atomic_2_374 : Implies Eq2 Eq374 := by
  intro α _ hLD hAx
  exact fun x y => ((congrL (y) ((hAx (x)).symm)).symm)

theorem atomic_3_10 : Implies Eq3 Eq10 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ y)))

theorem atomic_3_11 : Implies Eq3 Eq11 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_3_23 : Implies Eq3 Eq23 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans ((hAx ((x ▷ x)) (y)).symm) ((hAx (x) (x)).symm)).symm)

theorem atomic_3_26 : Implies Eq3 Eq26 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ y)) (z)).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_37 : Implies Eq3 Eq37 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans ((hAx (x) (x)).symm) (((hAx (x) (y)).symm).symm))

theorem atomic_3_52 : Implies Eq3 Eq52 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ (x ▷ y))))

theorem atomic_3_53 : Implies Eq3 Eq53 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (x ▷ z))))

theorem atomic_3_55 : Implies Eq3 Eq55 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ (y ▷ y))))

theorem atomic_3_56 : Implies Eq3 Eq56 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (y ▷ z))))

theorem atomic_3_58 : Implies Eq3 Eq58 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ y))))

theorem atomic_3_59 : Implies Eq3 Eq59 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ z))))

theorem atomic_3_60 : Implies Eq3 Eq60 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ w))))

theorem atomic_3_105 : Implies Eq3 Eq105 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ x) ▷ z)))

theorem atomic_3_107 : Implies Eq3 Eq107 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (((y ▷ y) ▷ y)))

theorem atomic_3_108 : Implies Eq3 Eq108 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ y) ▷ z)))

theorem atomic_3_110 : Implies Eq3 Eq110 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ y)))

theorem atomic_3_111 : Implies Eq3 Eq111 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ z)))

theorem atomic_3_112 : Implies Eq3 Eq112 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ w)))

theorem atomic_3_153 : Implies Eq3 Eq153 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans ((hAx ((x ▷ x)) ((y ▷ y))).symm) ((hAx (x) (x)).symm)).symm)

theorem atomic_3_154 : Implies Eq3 Eq154 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ x)) ((y ▷ z))).symm) ((hAx (x) (x)).symm)).symm)

theorem atomic_3_156 : Implies Eq3 Eq156 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans ((hAx ((x ▷ y)) ((x ▷ y))).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_157 : Implies Eq3 Eq157 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ y)) ((x ▷ z))).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_160 : Implies Eq3 Eq160 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ y)) ((y ▷ z))).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_162 : Implies Eq3 Eq162 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ y)) ((z ▷ y))).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_163 : Implies Eq3 Eq163 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ y)) ((z ▷ z))).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_164 : Implies Eq3 Eq164 := by
  intro α _ hLD hAx
  exact fun x y z w => ((Eq.trans ((hAx ((x ▷ y)) ((z ▷ w))).symm) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_203 : Implies Eq3 Eq203 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans ((hAx ((x ▷ (x ▷ x))) (y)).symm) ((hAx (x) ((x ▷ x))).symm)).symm)

theorem atomic_3_205 : Implies Eq3 Eq205 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans ((hAx ((x ▷ (x ▷ y))) (y)).symm) ((hAx (x) ((x ▷ y))).symm)).symm)

theorem atomic_3_206 : Implies Eq3 Eq206 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ (x ▷ y))) (z)).symm) ((hAx (x) ((x ▷ y))).symm)).symm)

theorem atomic_3_209 : Implies Eq3 Eq209 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ (y ▷ x))) (z)).symm) ((hAx (x) ((y ▷ x))).symm)).symm)

theorem atomic_3_212 : Implies Eq3 Eq212 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ (y ▷ y))) (z)).symm) ((hAx (x) ((y ▷ y))).symm)).symm)

theorem atomic_3_215 : Implies Eq3 Eq215 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans ((hAx ((x ▷ (y ▷ z))) (z)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)

theorem atomic_3_216 : Implies Eq3 Eq216 := by
  intro α _ hLD hAx
  exact fun x y z w => ((Eq.trans ((hAx ((x ▷ (y ▷ z))) (w)).symm) ((hAx (x) ((y ▷ z))).symm)).symm)

theorem atomic_3_255 : Implies Eq3 Eq255 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans (Eq.trans ((hAx (((x ▷ x) ▷ x)) (y)).symm) ((hAx ((x ▷ x)) (x)).symm)) ((hAx (x) (x)).symm)).symm)

theorem atomic_3_258 : Implies Eq3 Eq258 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans (Eq.trans ((hAx (((x ▷ x) ▷ y)) (z)).symm) ((hAx ((x ▷ x)) (y)).symm)) ((hAx (x) (x)).symm)).symm)

theorem atomic_3_261 : Implies Eq3 Eq261 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans (Eq.trans ((hAx (((x ▷ y) ▷ x)) (z)).symm) ((hAx ((x ▷ y)) (x)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_263 : Implies Eq3 Eq263 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans (Eq.trans ((hAx (((x ▷ y) ▷ y)) (y)).symm) ((hAx ((x ▷ y)) (y)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_264 : Implies Eq3 Eq264 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans (Eq.trans ((hAx (((x ▷ y) ▷ y)) (z)).symm) ((hAx ((x ▷ y)) (y)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_265 : Implies Eq3 Eq265 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans (Eq.trans ((hAx (((x ▷ y) ▷ z)) (x)).symm) ((hAx ((x ▷ y)) (z)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_266 : Implies Eq3 Eq266 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans (Eq.trans ((hAx (((x ▷ y) ▷ z)) (y)).symm) ((hAx ((x ▷ y)) (z)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_267 : Implies Eq3 Eq267 := by
  intro α _ hLD hAx
  exact fun x y z => ((Eq.trans (Eq.trans ((hAx (((x ▷ y) ▷ z)) (z)).symm) ((hAx ((x ▷ y)) (z)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_3_268 : Implies Eq3 Eq268 := by
  intro α _ hLD hAx
  exact fun x y z w => ((Eq.trans (Eq.trans ((hAx (((x ▷ y) ▷ z)) (w)).symm) ((hAx ((x ▷ y)) (z)).symm)) ((hAx (x) (y)).symm)).symm)

theorem atomic_4_12 : Implies Eq4 Eq12 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans ((hAx ((x ▷ x)) (y)).symm) ((hAx (x) (x)).symm)).symm)

theorem atomic_4_33 : Implies Eq4 Eq33 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ z)))

theorem atomic_4_61 : Implies Eq4 Eq61 := by
  intro α _ hLD hAx
  exact fun x y => ((Eq.trans (Eq.trans ((hAx ((x ▷ (x ▷ x))) (y)).symm) ((hAx ((x ▷ x)) (x)).symm)) ((hAx (x) (x)).symm)).symm)

theorem atomic_4_223 : Implies Eq4 Eq223 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (x ▷ z))))

theorem atomic_4_233 : Implies Eq4 Eq233 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (y ▷ z))))

theorem atomic_4_237 : Implies Eq4 Eq237 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) ((y ▷ (z ▷ x))))

theorem atomic_4_249 : Implies Eq4 Eq249 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) ((y ▷ (z ▷ w))))

theorem atomic_4_265 : Implies Eq4 Eq265 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((x ▷ y) ▷ z)))

theorem atomic_4_272 : Implies Eq4 Eq272 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (((y ▷ x) ▷ y)))

theorem atomic_4_275 : Implies Eq4 Eq275 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ x) ▷ z)))

theorem atomic_4_282 : Implies Eq4 Eq282 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) (((y ▷ y) ▷ y)))

theorem atomic_4_285 : Implies Eq4 Eq285 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ y) ▷ z)))

theorem atomic_4_293 : Implies Eq4 Eq293 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ y)))

theorem atomic_4_297 : Implies Eq4 Eq297 := by
  intro α _ hLD hAx
  exact fun x y z => (hAx (x) (((y ▷ z) ▷ z)))

theorem atomic_4_301 : Implies Eq4 Eq301 := by
  intro α _ hLD hAx
  exact fun x y z w => (hAx (x) (((y ▷ z) ▷ w)))

theorem atomic_4_335 : Implies Eq4 Eq335 := by
  intro α _ hLD hAx
  exact fun x y => (Eq.trans ((hAx (y) (x)).symm) ((Eq.trans ((hAx ((y ▷ y)) (y)).symm) ((hAx (y) (y)).symm)).symm))

theorem atomic_5_1 : Implies Eq5 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x)).symm).symm) ((hAx (y) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_6_1 : Implies Eq6 Eq1 := by
  intro α _ hLD hAx
  have s2 : ∀ x y : α, x = y := fun x y => (Eq.trans (((hAx (x) (x) (x)).symm).symm) ((hAx (y) (x) (x)).symm))
  exact fun x y => (s2 (x) (y))

theorem atomic_7_98 : Implies Eq7 Eq98 := by
  intro α _ hLD hAx
  have s4 : ∀ x y : α, (x ▷ (x ▷ y)) = (x ▷ ((x ▷ x) ▷ y)) := fun x y => (Eq.trans (congrL ((x ▷ y)) (((hAx (x)).symm).symm)) ((hLD (x) ((x ▷ x)) (y)).symm))
  exact fun x => ((Eq.trans ((s4 (x) (x)).symm) ((hAx (x)).symm)).symm)

theorem atomic_7_150 : Implies Eq7 Eq150 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = ((x ▷ x) ▷ (x ▷ x)) := fun x => ((Eq.trans ((hLD (x) (x) (x)).symm) ((hAx (x)).symm)).symm)
  exact fun x => (s2 (x))

theorem atomic_7_358 : Implies Eq7 Eq358 := by
  intro α _ hLD hAx
  have s2 : ∀ x : α, x = ((x ▷ x) ▷ (x ▷ x)) := fun x => ((Eq.trans ((hLD (x) (x) (x)).symm) ((hAx (x)).symm)).symm)
  have s10 : ∀ x : α, (x ▷ x) = ((x ▷ x) ▷ x) := fun x => ((Eq.trans (congrR ((x ▷ x)) (((s2 (x)).symm).symm)) ((hAx ((x ▷ x))).symm)).symm)
  exact fun x => (s10 (x))

theorem atomic_8_47 : Implies Eq8 Eq47 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((x ▷ y)))

theorem atomic_8_48 : Implies Eq8 Eq48 := by
  intro α _ hLD hAx
  exact fun x y => (hAx (x) ((y ▷ x)))

end

end SelfDistributive.AtomicEdges
