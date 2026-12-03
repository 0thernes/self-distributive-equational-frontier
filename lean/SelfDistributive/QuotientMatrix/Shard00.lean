module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 00 (classes 0..6, 728 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_0_0 : FinImplies Eq0 Eq0 := fun _ _ _ h => h
theorem q_0_1 : ¬ FinImplies Eq0 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_2 : ¬ FinImplies Eq0 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_3 : ¬ FinImplies Eq0 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_4 : ¬ FinImplies Eq0 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_5 : ¬ FinImplies Eq0 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_6 : ¬ FinImplies Eq0 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_7 : ¬ FinImplies Eq0 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_8 : ¬ FinImplies Eq0 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_9 : ¬ FinImplies Eq0 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_10 : ¬ FinImplies Eq0 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_11 : ¬ FinImplies Eq0 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_12 : ¬ FinImplies Eq0 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_13 : ¬ FinImplies Eq0 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_14 : ¬ FinImplies Eq0 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_15 : ¬ FinImplies Eq0 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_16 : ¬ FinImplies Eq0 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_17 : ¬ FinImplies Eq0 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_18 : ¬ FinImplies Eq0 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_19 : ¬ FinImplies Eq0 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_20 : ¬ FinImplies Eq0 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_21 : ¬ FinImplies Eq0 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_22 : ¬ FinImplies Eq0 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_23 : ¬ FinImplies Eq0 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_24 : ¬ FinImplies Eq0 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_25 : ¬ FinImplies Eq0 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_26 : ¬ FinImplies Eq0 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_27 : ¬ FinImplies Eq0 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_28 : ¬ FinImplies Eq0 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_29 : ¬ FinImplies Eq0 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_30 : ¬ FinImplies Eq0 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_31 : ¬ FinImplies Eq0 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_32 : ¬ FinImplies Eq0 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_33 : ¬ FinImplies Eq0 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_34 : ¬ FinImplies Eq0 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_35 : ¬ FinImplies Eq0 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_36 : ¬ FinImplies Eq0 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_37 : ¬ FinImplies Eq0 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_38 : ¬ FinImplies Eq0 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_39 : ¬ FinImplies Eq0 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_40 : ¬ FinImplies Eq0 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_41 : ¬ FinImplies Eq0 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_42 : ¬ FinImplies Eq0 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_43 : ¬ FinImplies Eq0 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_44 : ¬ FinImplies Eq0 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_45 : ¬ FinImplies Eq0 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_46 : ¬ FinImplies Eq0 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_47 : ¬ FinImplies Eq0 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_48 : ¬ FinImplies Eq0 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_49 : ¬ FinImplies Eq0 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_50 : ¬ FinImplies Eq0 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_51 : ¬ FinImplies Eq0 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_52 : ¬ FinImplies Eq0 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_53 : ¬ FinImplies Eq0 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_54 : ¬ FinImplies Eq0 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_55 : ¬ FinImplies Eq0 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_56 : ¬ FinImplies Eq0 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_57 : ¬ FinImplies Eq0 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_58 : ¬ FinImplies Eq0 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_59 : ¬ FinImplies Eq0 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_60 : ¬ FinImplies Eq0 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_61 : ¬ FinImplies Eq0 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_62 : ¬ FinImplies Eq0 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_63 : ¬ FinImplies Eq0 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_64 : ¬ FinImplies Eq0 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_65 : ¬ FinImplies Eq0 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq0 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_66 : ¬ FinImplies Eq0 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_67 : ¬ FinImplies Eq0 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_68 : ¬ FinImplies Eq0 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_69 : ¬ FinImplies Eq0 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_70 : ¬ FinImplies Eq0 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_71 : ¬ FinImplies Eq0 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_72 : ¬ FinImplies Eq0 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_73 : ¬ FinImplies Eq0 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_74 : ¬ FinImplies Eq0 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_75 : ¬ FinImplies Eq0 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq0 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_76 : ¬ FinImplies Eq0 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_77 : ¬ FinImplies Eq0 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_78 : ¬ FinImplies Eq0 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_79 : ¬ FinImplies Eq0 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_80 : ¬ FinImplies Eq0 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_81 : ¬ FinImplies Eq0 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_82 : ¬ FinImplies Eq0 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_83 : ¬ FinImplies Eq0 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_84 : ¬ FinImplies Eq0 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq0 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_85 : ¬ FinImplies Eq0 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_86 : ¬ FinImplies Eq0 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_87 : ¬ FinImplies Eq0 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_88 : ¬ FinImplies Eq0 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_89 : ¬ FinImplies Eq0 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_90 : ¬ FinImplies Eq0 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_91 : ¬ FinImplies Eq0 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_92 : ¬ FinImplies Eq0 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_93 : ¬ FinImplies Eq0 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_94 : ¬ FinImplies Eq0 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_95 : ¬ FinImplies Eq0 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_96 : ¬ FinImplies Eq0 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_97 : ¬ FinImplies Eq0 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq0 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_98 : ¬ FinImplies Eq0 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_99 : ¬ FinImplies Eq0 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_100 : ¬ FinImplies Eq0 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_0_101 : ¬ FinImplies Eq0 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_102 : ¬ FinImplies Eq0 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq0 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_0_103 : ¬ FinImplies Eq0 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq0 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_1_0 : FinImplies Eq1 Eq0 := (((atomic_1_13.toFin.trans atomic_13_364.toFin).trans atomic_364_358.toFin).trans atomic_358_0.toFin)
theorem q_1_1 : FinImplies Eq1 Eq1 := fun _ _ _ h => h
theorem q_1_2 : FinImplies Eq1 Eq2 := (atomic_1_62.toFin.trans atomic_62_2.toFin)
theorem q_1_3 : FinImplies Eq1 Eq3 := atomic_1_3.toFin
theorem q_1_4 : FinImplies Eq1 Eq4 := atomic_1_4.toFin
theorem q_1_5 : FinImplies Eq1 Eq7 := ((atomic_1_62.toFin.trans atomic_62_2.toFin).trans atomic_2_7.toFin)
theorem q_1_6 : FinImplies Eq1 Eq8 := ((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_8.toFin)
theorem q_1_7 : FinImplies Eq1 Eq9 := (((atomic_1_3.toFin.trans atomic_3_265.toFin).trans atomic_265_161.toFin).trans atomic_161_9.toFin)
theorem q_1_8 : FinImplies Eq1 Eq12 := (atomic_1_4.toFin.trans atomic_4_12.toFin)
theorem q_1_9 : FinImplies Eq1 Eq13 := atomic_1_13.toFin
theorem q_1_10 : FinImplies Eq1 Eq15 := (((atomic_1_4.toFin.trans atomic_4_12.toFin).trans atomic_12_137.toFin).trans atomic_137_15.toFin)
theorem q_1_11 : FinImplies Eq1 Eq22 := ((atomic_1_62.toFin.trans atomic_62_2.toFin).trans atomic_2_22.toFin)
theorem q_1_12 : FinImplies Eq1 Eq24 := ((atomic_1_4.toFin.trans atomic_4_223.toFin).trans atomic_223_24.toFin)
theorem q_1_13 : FinImplies Eq1 Eq25 := ((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_25.toFin)
theorem q_1_14 : FinImplies Eq1 Eq27 := ((atomic_1_4.toFin.trans atomic_4_237.toFin).trans atomic_237_27.toFin)
theorem q_1_15 : FinImplies Eq1 Eq30 := ((atomic_1_4.toFin.trans atomic_4_223.toFin).trans atomic_223_30.toFin)
theorem q_1_16 : FinImplies Eq1 Eq37 := (atomic_1_3.toFin.trans atomic_3_37.toFin)
theorem q_1_17 : FinImplies Eq1 Eq38 := ((atomic_1_4.toFin.trans atomic_4_12.toFin).trans atomic_12_38.toFin)
theorem q_1_18 : FinImplies Eq1 Eq39 := (((((atomic_1_40.toFin.trans atomic_40_365.toFin).trans atomic_365_370.toFin).trans atomic_370_367.toFin).trans atomicFin_367_313).trans atomic_313_39.toFin)
theorem q_1_19 : FinImplies Eq1 Eq40 := atomic_1_40.toFin
theorem q_1_20 : FinImplies Eq1 Eq42 := ((atomic_1_40.toFin.trans atomic_40_331.toFin).trans atomic_331_42.toFin)
theorem q_1_21 : FinImplies Eq1 Eq46 := ((atomic_1_62.toFin.trans atomic_62_2.toFin).trans atomic_2_46.toFin)
theorem q_1_22 : FinImplies Eq1 Eq47 := (((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_8.toFin).trans atomic_8_47.toFin)
theorem q_1_23 : FinImplies Eq1 Eq48 := (((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_8.toFin).trans atomic_8_48.toFin)
theorem q_1_24 : FinImplies Eq1 Eq51 := ((atomic_1_4.toFin.trans atomic_4_61.toFin).trans atomic_61_51.toFin)
theorem q_1_25 : FinImplies Eq1 Eq52 := (atomic_1_3.toFin.trans atomic_3_52.toFin)
theorem q_1_26 : FinImplies Eq1 Eq54 := (((atomic_1_4.toFin.trans atomic_4_61.toFin).trans atomic_61_51.toFin).trans atomic_51_54.toFin)
theorem q_1_27 : FinImplies Eq1 Eq61 := (atomic_1_4.toFin.trans atomic_4_61.toFin)
theorem q_1_28 : FinImplies Eq1 Eq62 := atomic_1_62.toFin
theorem q_1_29 : FinImplies Eq1 Eq64 := ((atomic_1_4.toFin.trans atomic_4_61.toFin).trans atomic_61_64.toFin)
theorem q_1_30 : FinImplies Eq1 Eq71 := ((atomic_1_4.toFin.trans atomic_4_61.toFin).trans atomic_61_71.toFin)
theorem q_1_31 : FinImplies Eq1 Eq72 := atomic_1_72.toFin
theorem q_1_32 : FinImplies Eq1 Eq74 := ((atomic_1_4.toFin.trans atomic_4_61.toFin).trans atomic_61_74.toFin)
theorem q_1_33 : FinImplies Eq1 Eq100 := (((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_8.toFin).trans atomic_8_100.toFin)
theorem q_1_34 : FinImplies Eq1 Eq101 := (((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_8.toFin).trans atomic_8_101.toFin)
theorem q_1_35 : FinImplies Eq1 Eq103 := ((((atomic_1_3.toFin.trans atomic_3_265.toFin).trans atomic_265_161.toFin).trans atomic_161_9.toFin).trans atomic_9_103.toFin)
theorem q_1_36 : FinImplies Eq1 Eq116 := (((atomic_1_4.toFin.trans atomic_4_12.toFin).trans atomic_12_137.toFin).trans atomic_137_116.toFin)
theorem q_1_37 : FinImplies Eq1 Eq117 := atomic_1_117.toFin
theorem q_1_38 : FinImplies Eq1 Eq123 := ((atomic_1_4.toFin.trans atomic_4_12.toFin).trans atomic_12_123.toFin)
theorem q_1_39 : FinImplies Eq1 Eq137 := ((atomic_1_4.toFin.trans atomic_4_12.toFin).trans atomic_12_137.toFin)
theorem q_1_40 : FinImplies Eq1 Eq158 := ((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_158.toFin)
theorem q_1_41 : FinImplies Eq1 Eq160 := (atomic_1_3.toFin.trans atomic_3_160.toFin)
theorem q_1_42 : FinImplies Eq1 Eq161 := ((atomic_1_3.toFin.trans atomic_3_265.toFin).trans atomic_265_161.toFin)
theorem q_1_43 : FinImplies Eq1 Eq165 := (((atomic_1_4.toFin.trans atomic_4_12.toFin).trans atomic_12_137.toFin).trans atomic_137_165.toFin)
theorem q_1_44 : FinImplies Eq1 Eq166 := atomic_1_166.toFin
theorem q_1_45 : FinImplies Eq1 Eq202 := (((atomic_1_62.toFin.trans atomic_62_2.toFin).trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_1_46 : FinImplies Eq1 Eq204 := (((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_8.toFin).trans atomic_8_204.toFin)
theorem q_1_47 : FinImplies Eq1 Eq205 := (atomic_1_3.toFin.trans atomic_3_205.toFin)
theorem q_1_48 : FinImplies Eq1 Eq207 := (((atomic_1_4.toFin.trans atomic_4_223.toFin).trans atomic_223_24.toFin).trans atomic_24_207.toFin)
theorem q_1_49 : FinImplies Eq1 Eq208 := ((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_208.toFin)
theorem q_1_50 : FinImplies Eq1 Eq210 := (((atomic_1_4.toFin.trans atomic_4_223.toFin).trans atomic_223_24.toFin).trans atomic_24_210.toFin)
theorem q_1_51 : FinImplies Eq1 Eq217 := (((atomic_1_4.toFin.trans atomic_4_223.toFin).trans atomic_223_30.toFin).trans atomic_30_217.toFin)
theorem q_1_52 : FinImplies Eq1 Eq220 := ((atomic_1_4.toFin.trans atomic_4_272.toFin).trans atomic_272_220.toFin)
theorem q_1_53 : FinImplies Eq1 Eq223 := (atomic_1_4.toFin.trans atomic_4_223.toFin)
theorem q_1_54 : FinImplies Eq1 Eq227 := ((atomic_1_4.toFin.trans atomic_4_237.toFin).trans atomic_237_227.toFin)
theorem q_1_55 : FinImplies Eq1 Eq230 := (((atomic_1_4.toFin.trans atomic_4_223.toFin).trans atomic_223_30.toFin).trans atomic_30_230.toFin)
theorem q_1_56 : FinImplies Eq1 Eq237 := (atomic_1_4.toFin.trans atomic_4_237.toFin)
theorem q_1_57 : FinImplies Eq1 Eq256 := ((atomic_1_3.toFin.trans atomic_3_265.toFin).trans atomic_265_256.toFin)
theorem q_1_58 : FinImplies Eq1 Eq259 := (((atomic_1_3.toFin.trans atomic_3_265.toFin).trans atomic_265_256.toFin).trans atomic_256_259.toFin)
theorem q_1_59 : FinImplies Eq1 Eq262 := (((atomic_1_3.toFin.trans atomic_3_160.toFin).trans atomic_160_25.toFin).trans atomic_25_262.toFin)
theorem q_1_60 : FinImplies Eq1 Eq263 := (atomic_1_3.toFin.trans atomic_3_263.toFin)
theorem q_1_61 : FinImplies Eq1 Eq265 := (atomic_1_3.toFin.trans atomic_3_265.toFin)
theorem q_1_62 : FinImplies Eq1 Eq269 := (((atomic_1_4.toFin.trans atomic_4_237.toFin).trans atomic_237_27.toFin).trans atomic_27_269.toFin)
theorem q_1_63 : FinImplies Eq1 Eq270 := atomic_1_270.toFin
theorem q_1_64 : FinImplies Eq1 Eq272 := (atomic_1_4.toFin.trans atomic_4_272.toFin)
theorem q_1_65 : FinImplies Eq1 Eq306 := (((atomic_1_13.toFin.trans atomic_13_364.toFin).trans atomic_364_312.toFin).trans atomic_312_306.toFin)
theorem q_1_66 : FinImplies Eq1 Eq307 := ((((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_362.toFin).trans atomic_362_310.toFin).trans atomic_310_307.toFin)
theorem q_1_67 : FinImplies Eq1 Eq308 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_328.toFin).trans atomic_328_308.toFin)
theorem q_1_68 : FinImplies Eq1 Eq309 := ((((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_362.toFin).trans atomic_362_310.toFin).trans atomic_310_309.toFin)
theorem q_1_69 : FinImplies Eq1 Eq310 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_362.toFin).trans atomic_362_310.toFin)
theorem q_1_70 : FinImplies Eq1 Eq311 := ((atomic_1_4.toFin.trans atomic_4_223.toFin).trans atomic_223_311.toFin)
theorem q_1_71 : FinImplies Eq1 Eq312 := ((atomic_1_13.toFin.trans atomic_13_364.toFin).trans atomic_364_312.toFin)
theorem q_1_72 : FinImplies Eq1 Eq313 := ((((atomic_1_40.toFin.trans atomic_40_365.toFin).trans atomic_365_370.toFin).trans atomic_370_367.toFin).trans atomicFin_367_313)
theorem q_1_73 : FinImplies Eq1 Eq314 := (((atomic_1_4.toFin.trans atomic_4_335.toFin).trans atomic_335_317.toFin).trans atomic_317_314.toFin)
theorem q_1_74 : FinImplies Eq1 Eq317 := ((atomic_1_4.toFin.trans atomic_4_335.toFin).trans atomic_335_317.toFin)
theorem q_1_75 : FinImplies Eq1 Eq322 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_328.toFin).trans atomic_328_322.toFin)
theorem q_1_76 : FinImplies Eq1 Eq324 := ((((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_378.toFin).trans atomic_378_326.toFin).trans atomic_326_324.toFin)
theorem q_1_77 : FinImplies Eq1 Eq325 := ((atomic_1_40.toFin.trans atomic_40_331.toFin).trans atomic_331_325.toFin)
theorem q_1_78 : FinImplies Eq1 Eq326 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_378.toFin).trans atomic_378_326.toFin)
theorem q_1_79 : FinImplies Eq1 Eq328 := ((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_328.toFin)
theorem q_1_80 : FinImplies Eq1 Eq331 := (atomic_1_40.toFin.trans atomic_40_331.toFin)
theorem q_1_81 : FinImplies Eq1 Eq332 := ((atomic_1_4.toFin.trans atomic_4_335.toFin).trans atomic_335_332.toFin)
theorem q_1_82 : FinImplies Eq1 Eq334 := (atomic_1_40.toFin.trans atomic_40_334.toFin)
theorem q_1_83 : FinImplies Eq1 Eq335 := (atomic_1_4.toFin.trans atomic_4_335.toFin)
theorem q_1_84 : FinImplies Eq1 Eq358 := ((atomic_1_13.toFin.trans atomic_13_364.toFin).trans atomic_364_358.toFin)
theorem q_1_85 : FinImplies Eq1 Eq359 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_362.toFin).trans atomic_362_359.toFin)
theorem q_1_86 : FinImplies Eq1 Eq360 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_362.toFin).trans atomic_362_360.toFin)
theorem q_1_87 : FinImplies Eq1 Eq361 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_362.toFin).trans atomic_362_361.toFin)
theorem q_1_88 : FinImplies Eq1 Eq362 := ((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_362.toFin)
theorem q_1_89 : FinImplies Eq1 Eq363 := (((atomic_1_40.toFin.trans atomic_40_365.toFin).trans atomic_365_369.toFin).trans atomic_369_363.toFin)
theorem q_1_90 : FinImplies Eq1 Eq364 := (atomic_1_13.toFin.trans atomic_13_364.toFin)
theorem q_1_91 : FinImplies Eq1 Eq365 := (atomic_1_40.toFin.trans atomic_40_365.toFin)
theorem q_1_92 : FinImplies Eq1 Eq366 := (((atomic_1_40.toFin.trans atomic_40_365.toFin).trans atomic_365_369.toFin).trans atomic_369_366.toFin)
theorem q_1_93 : FinImplies Eq1 Eq367 := (((atomic_1_40.toFin.trans atomic_40_365.toFin).trans atomic_365_370.toFin).trans atomic_370_367.toFin)
theorem q_1_94 : FinImplies Eq1 Eq369 := ((atomic_1_40.toFin.trans atomic_40_365.toFin).trans atomic_365_369.toFin)
theorem q_1_95 : FinImplies Eq1 Eq370 := ((atomic_1_40.toFin.trans atomic_40_365.toFin).trans atomic_365_370.toFin)
theorem q_1_96 : FinImplies Eq1 Eq371 := ((atomic_1_40.toFin.trans atomic_40_365.toFin).trans atomic_365_371.toFin)
theorem q_1_97 : FinImplies Eq1 Eq374 := ((atomic_1_40.toFin.trans atomic_40_331.toFin).trans atomic_331_374.toFin)
theorem q_1_98 : FinImplies Eq1 Eq377 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_378.toFin).trans atomic_378_377.toFin)
theorem q_1_99 : FinImplies Eq1 Eq378 := ((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_378.toFin)
theorem q_1_100 : FinImplies Eq1 Eq380 := (((atomic_1_3.toFin.trans atomic_3_37.toFin).trans atomic_37_328.toFin).trans atomic_328_380.toFin)
theorem q_1_101 : FinImplies Eq1 Eq383 := (atomic_1_40.toFin.trans atomic_40_383.toFin)
theorem q_1_102 : FinImplies Eq1 Eq384 := (((atomic_1_4.toFin.trans atomic_4_335.toFin).trans atomic_335_332.toFin).trans atomic_332_384.toFin)
theorem q_1_103 : FinImplies Eq1 Eq394 := (((atomic_1_4.toFin.trans atomic_4_12.toFin).trans atomic_12_38.toFin).trans atomic_38_394.toFin)
theorem q_2_0 : FinImplies Eq2 Eq0 := ((atomic_2_7.toFin.trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_2_1 : ¬ FinImplies Eq2 Eq1 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_2 : FinImplies Eq2 Eq2 := fun _ _ _ h => h
theorem q_2_3 : ¬ FinImplies Eq2 Eq3 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_4 : ¬ FinImplies Eq2 Eq4 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_5 : FinImplies Eq2 Eq7 := atomic_2_7.toFin
theorem q_2_6 : ¬ FinImplies Eq2 Eq8 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_7 : ¬ FinImplies Eq2 Eq9 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_8 : ¬ FinImplies Eq2 Eq12 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_9 : ¬ FinImplies Eq2 Eq13 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_10 : ¬ FinImplies Eq2 Eq15 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_11 : FinImplies Eq2 Eq22 := atomic_2_22.toFin
theorem q_2_12 : ¬ FinImplies Eq2 Eq24 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_13 : ¬ FinImplies Eq2 Eq25 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_14 : ¬ FinImplies Eq2 Eq27 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_15 : ¬ FinImplies Eq2 Eq30 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_16 : ¬ FinImplies Eq2 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_17 : ¬ FinImplies Eq2 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_18 : ¬ FinImplies Eq2 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_19 : ¬ FinImplies Eq2 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_20 : ¬ FinImplies Eq2 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_21 : FinImplies Eq2 Eq46 := atomic_2_46.toFin
theorem q_2_22 : ¬ FinImplies Eq2 Eq47 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_23 : ¬ FinImplies Eq2 Eq48 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_24 : ¬ FinImplies Eq2 Eq51 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_25 : ¬ FinImplies Eq2 Eq52 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_26 : ¬ FinImplies Eq2 Eq54 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_27 : ¬ FinImplies Eq2 Eq61 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_28 : ¬ FinImplies Eq2 Eq62 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_29 : ¬ FinImplies Eq2 Eq64 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_30 : ¬ FinImplies Eq2 Eq71 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_31 : ¬ FinImplies Eq2 Eq72 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_32 : ¬ FinImplies Eq2 Eq74 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_33 : ¬ FinImplies Eq2 Eq100 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_34 : ¬ FinImplies Eq2 Eq101 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_35 : ¬ FinImplies Eq2 Eq103 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_36 : ¬ FinImplies Eq2 Eq116 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_37 : ¬ FinImplies Eq2 Eq117 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_38 : ¬ FinImplies Eq2 Eq123 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_39 : ¬ FinImplies Eq2 Eq137 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_40 : ¬ FinImplies Eq2 Eq158 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_41 : ¬ FinImplies Eq2 Eq160 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_42 : ¬ FinImplies Eq2 Eq161 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_43 : ¬ FinImplies Eq2 Eq165 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_44 : ¬ FinImplies Eq2 Eq166 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_45 : FinImplies Eq2 Eq202 := (atomic_2_22.toFin.trans atomic_22_202.toFin)
theorem q_2_46 : ¬ FinImplies Eq2 Eq204 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_47 : ¬ FinImplies Eq2 Eq205 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_48 : ¬ FinImplies Eq2 Eq207 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_49 : ¬ FinImplies Eq2 Eq208 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_50 : ¬ FinImplies Eq2 Eq210 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_51 : ¬ FinImplies Eq2 Eq217 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_52 : ¬ FinImplies Eq2 Eq220 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_53 : ¬ FinImplies Eq2 Eq223 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_54 : ¬ FinImplies Eq2 Eq227 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_55 : ¬ FinImplies Eq2 Eq230 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_56 : ¬ FinImplies Eq2 Eq237 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_57 : ¬ FinImplies Eq2 Eq256 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_58 : ¬ FinImplies Eq2 Eq259 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_59 : ¬ FinImplies Eq2 Eq262 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_60 : ¬ FinImplies Eq2 Eq263 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_61 : ¬ FinImplies Eq2 Eq265 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_62 : ¬ FinImplies Eq2 Eq269 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_63 : ¬ FinImplies Eq2 Eq270 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_64 : ¬ FinImplies Eq2 Eq272 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_65 : FinImplies Eq2 Eq306 := (atomic_2_22.toFin.trans atomic_22_306.toFin)
theorem q_2_66 : ¬ FinImplies Eq2 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_67 : ¬ FinImplies Eq2 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_68 : ¬ FinImplies Eq2 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_69 : ¬ FinImplies Eq2 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_70 : ¬ FinImplies Eq2 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_71 : ¬ FinImplies Eq2 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_72 : ¬ FinImplies Eq2 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_73 : ¬ FinImplies Eq2 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_74 : ¬ FinImplies Eq2 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_75 : ¬ FinImplies Eq2 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_76 : ¬ FinImplies Eq2 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_77 : FinImplies Eq2 Eq325 := atomic_2_325.toFin
theorem q_2_78 : ¬ FinImplies Eq2 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_79 : ¬ FinImplies Eq2 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_80 : ¬ FinImplies Eq2 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_81 : ¬ FinImplies Eq2 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_82 : ¬ FinImplies Eq2 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_83 : ¬ FinImplies Eq2 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_84 : FinImplies Eq2 Eq358 := (atomic_2_7.toFin.trans atomic_7_358.toFin)
theorem q_2_85 : ¬ FinImplies Eq2 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_86 : ¬ FinImplies Eq2 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_87 : ¬ FinImplies Eq2 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_88 : ¬ FinImplies Eq2 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_89 : ¬ FinImplies Eq2 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_90 : ¬ FinImplies Eq2 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_91 : ¬ FinImplies Eq2 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_92 : ¬ FinImplies Eq2 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_93 : ¬ FinImplies Eq2 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_94 : ¬ FinImplies Eq2 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_95 : ¬ FinImplies Eq2 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_96 : ¬ FinImplies Eq2 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_97 : FinImplies Eq2 Eq374 := atomic_2_374.toFin
theorem q_2_98 : ¬ FinImplies Eq2 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_99 : ¬ FinImplies Eq2 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_100 : ¬ FinImplies Eq2 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_2_101 : ¬ FinImplies Eq2 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_102 : ¬ FinImplies Eq2 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq2 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_2_103 : ¬ FinImplies Eq2 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq2 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_0 : FinImplies Eq3 Eq0 := ((((atomic_3_37.toFin.trans atomic_37_328.toFin).trans atomic_328_308.toFin).trans atomic_308_306.toFin).trans atomic_306_0.toFin)
theorem q_3_1 : ¬ FinImplies Eq3 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_2 : FinImplies Eq3 Eq2 := (atomic_3_52.toFin.trans atomic_52_2.toFin)
theorem q_3_3 : FinImplies Eq3 Eq3 := fun _ _ _ h => h
theorem q_3_4 : ¬ FinImplies Eq3 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_5 : FinImplies Eq3 Eq7 := ((atomic_3_52.toFin.trans atomic_52_2.toFin).trans atomic_2_7.toFin)
theorem q_3_6 : FinImplies Eq3 Eq8 := (atomic_3_160.toFin.trans atomic_160_8.toFin)
theorem q_3_7 : FinImplies Eq3 Eq9 := ((atomic_3_265.toFin.trans atomic_265_161.toFin).trans atomic_161_9.toFin)
theorem q_3_8 : ¬ FinImplies Eq3 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_9 : ¬ FinImplies Eq3 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_10 : ¬ FinImplies Eq3 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_11 : FinImplies Eq3 Eq22 := ((atomic_3_52.toFin.trans atomic_52_2.toFin).trans atomic_2_22.toFin)
theorem q_3_12 : FinImplies Eq3 Eq24 := ((atomic_3_265.toFin.trans atomic_265_256.toFin).trans atomic_256_24.toFin)
theorem q_3_13 : FinImplies Eq3 Eq25 := (atomic_3_160.toFin.trans atomic_160_25.toFin)
theorem q_3_14 : ¬ FinImplies Eq3 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_15 : ¬ FinImplies Eq3 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_16 : FinImplies Eq3 Eq37 := atomic_3_37.toFin
theorem q_3_17 : ¬ FinImplies Eq3 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_18 : ¬ FinImplies Eq3 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_19 : ¬ FinImplies Eq3 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_20 : ¬ FinImplies Eq3 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_21 : FinImplies Eq3 Eq46 := ((atomic_3_52.toFin.trans atomic_52_2.toFin).trans atomic_2_46.toFin)
theorem q_3_22 : FinImplies Eq3 Eq47 := ((atomic_3_160.toFin.trans atomic_160_8.toFin).trans atomic_8_47.toFin)
theorem q_3_23 : FinImplies Eq3 Eq48 := ((atomic_3_160.toFin.trans atomic_160_8.toFin).trans atomic_8_48.toFin)
theorem q_3_24 : FinImplies Eq3 Eq51 := ((atomic_3_265.toFin.trans atomic_265_256.toFin).trans atomic_256_51.toFin)
theorem q_3_25 : FinImplies Eq3 Eq52 := atomic_3_52.toFin
theorem q_3_26 : FinImplies Eq3 Eq54 := (((atomic_3_265.toFin.trans atomic_265_256.toFin).trans atomic_256_51.toFin).trans atomic_51_54.toFin)
theorem q_3_27 : ¬ FinImplies Eq3 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_28 : ¬ FinImplies Eq3 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_29 : ¬ FinImplies Eq3 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_30 : ¬ FinImplies Eq3 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_31 : ¬ FinImplies Eq3 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_32 : ¬ FinImplies Eq3 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_33 : FinImplies Eq3 Eq100 := ((atomic_3_160.toFin.trans atomic_160_8.toFin).trans atomic_8_100.toFin)
theorem q_3_34 : FinImplies Eq3 Eq101 := ((atomic_3_160.toFin.trans atomic_160_8.toFin).trans atomic_8_101.toFin)
theorem q_3_35 : FinImplies Eq3 Eq103 := (((atomic_3_265.toFin.trans atomic_265_161.toFin).trans atomic_161_9.toFin).trans atomic_9_103.toFin)
theorem q_3_36 : ¬ FinImplies Eq3 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_37 : ¬ FinImplies Eq3 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_38 : ¬ FinImplies Eq3 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_39 : ¬ FinImplies Eq3 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_40 : FinImplies Eq3 Eq158 := (atomic_3_160.toFin.trans atomic_160_158.toFin)
theorem q_3_41 : FinImplies Eq3 Eq160 := atomic_3_160.toFin
theorem q_3_42 : FinImplies Eq3 Eq161 := (atomic_3_265.toFin.trans atomic_265_161.toFin)
theorem q_3_43 : ¬ FinImplies Eq3 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_44 : ¬ FinImplies Eq3 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_45 : FinImplies Eq3 Eq202 := (((atomic_3_52.toFin.trans atomic_52_2.toFin).trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_3_46 : FinImplies Eq3 Eq204 := ((atomic_3_160.toFin.trans atomic_160_8.toFin).trans atomic_8_204.toFin)
theorem q_3_47 : FinImplies Eq3 Eq205 := atomic_3_205.toFin
theorem q_3_48 : FinImplies Eq3 Eq207 := (((atomic_3_265.toFin.trans atomic_265_256.toFin).trans atomic_256_24.toFin).trans atomic_24_207.toFin)
theorem q_3_49 : FinImplies Eq3 Eq208 := (atomic_3_160.toFin.trans atomic_160_208.toFin)
theorem q_3_50 : FinImplies Eq3 Eq210 := (((atomic_3_265.toFin.trans atomic_265_256.toFin).trans atomic_256_24.toFin).trans atomic_24_210.toFin)
theorem q_3_51 : ¬ FinImplies Eq3 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_52 : ¬ FinImplies Eq3 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_53 : ¬ FinImplies Eq3 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_54 : ¬ FinImplies Eq3 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_55 : ¬ FinImplies Eq3 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_56 : ¬ FinImplies Eq3 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_57 : FinImplies Eq3 Eq256 := (atomic_3_265.toFin.trans atomic_265_256.toFin)
theorem q_3_58 : FinImplies Eq3 Eq259 := ((atomic_3_265.toFin.trans atomic_265_256.toFin).trans atomic_256_259.toFin)
theorem q_3_59 : FinImplies Eq3 Eq262 := ((atomic_3_160.toFin.trans atomic_160_25.toFin).trans atomic_25_262.toFin)
theorem q_3_60 : FinImplies Eq3 Eq263 := atomic_3_263.toFin
theorem q_3_61 : FinImplies Eq3 Eq265 := atomic_3_265.toFin
theorem q_3_62 : ¬ FinImplies Eq3 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_63 : ¬ FinImplies Eq3 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_64 : ¬ FinImplies Eq3 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_65 : FinImplies Eq3 Eq306 := (((atomic_3_37.toFin.trans atomic_37_328.toFin).trans atomic_328_308.toFin).trans atomic_308_306.toFin)
theorem q_3_66 : FinImplies Eq3 Eq307 := (((atomic_3_37.toFin.trans atomic_37_362.toFin).trans atomic_362_310.toFin).trans atomic_310_307.toFin)
theorem q_3_67 : FinImplies Eq3 Eq308 := ((atomic_3_37.toFin.trans atomic_37_328.toFin).trans atomic_328_308.toFin)
theorem q_3_68 : FinImplies Eq3 Eq309 := (((atomic_3_37.toFin.trans atomic_37_362.toFin).trans atomic_362_310.toFin).trans atomic_310_309.toFin)
theorem q_3_69 : FinImplies Eq3 Eq310 := ((atomic_3_37.toFin.trans atomic_37_362.toFin).trans atomic_362_310.toFin)
theorem q_3_70 : ¬ FinImplies Eq3 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_71 : ¬ FinImplies Eq3 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_72 : ¬ FinImplies Eq3 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_73 : ¬ FinImplies Eq3 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_74 : ¬ FinImplies Eq3 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_75 : FinImplies Eq3 Eq322 := ((atomic_3_37.toFin.trans atomic_37_328.toFin).trans atomic_328_322.toFin)
theorem q_3_76 : FinImplies Eq3 Eq324 := (((atomic_3_37.toFin.trans atomic_37_378.toFin).trans atomic_378_326.toFin).trans atomic_326_324.toFin)
theorem q_3_77 : FinImplies Eq3 Eq325 := ((atomic_3_37.toFin.trans atomic_37_328.toFin).trans atomic_328_325.toFin)
theorem q_3_78 : FinImplies Eq3 Eq326 := ((atomic_3_37.toFin.trans atomic_37_378.toFin).trans atomic_378_326.toFin)
theorem q_3_79 : FinImplies Eq3 Eq328 := (atomic_3_37.toFin.trans atomic_37_328.toFin)
theorem q_3_80 : ¬ FinImplies Eq3 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_81 : ¬ FinImplies Eq3 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_82 : ¬ FinImplies Eq3 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_83 : ¬ FinImplies Eq3 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_84 : FinImplies Eq3 Eq358 := (((atomic_3_37.toFin.trans atomic_37_328.toFin).trans atomic_328_325.toFin).trans atomic_325_358.toFin)
theorem q_3_85 : FinImplies Eq3 Eq359 := ((atomic_3_37.toFin.trans atomic_37_362.toFin).trans atomic_362_359.toFin)
theorem q_3_86 : FinImplies Eq3 Eq360 := ((atomic_3_37.toFin.trans atomic_37_362.toFin).trans atomic_362_360.toFin)
theorem q_3_87 : FinImplies Eq3 Eq361 := ((atomic_3_37.toFin.trans atomic_37_362.toFin).trans atomic_362_361.toFin)
theorem q_3_88 : FinImplies Eq3 Eq362 := (atomic_3_37.toFin.trans atomic_37_362.toFin)
theorem q_3_89 : ¬ FinImplies Eq3 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_90 : ¬ FinImplies Eq3 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_91 : ¬ FinImplies Eq3 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_92 : ¬ FinImplies Eq3 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_93 : ¬ FinImplies Eq3 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_94 : ¬ FinImplies Eq3 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_95 : ¬ FinImplies Eq3 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_96 : ¬ FinImplies Eq3 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_3_97 : FinImplies Eq3 Eq374 := ((atomic_3_52.toFin.trans atomic_52_2.toFin).trans atomic_2_374.toFin)
theorem q_3_98 : FinImplies Eq3 Eq377 := ((atomic_3_37.toFin.trans atomic_37_378.toFin).trans atomic_378_377.toFin)
theorem q_3_99 : FinImplies Eq3 Eq378 := (atomic_3_37.toFin.trans atomic_37_378.toFin)
theorem q_3_100 : FinImplies Eq3 Eq380 := ((atomic_3_37.toFin.trans atomic_37_328.toFin).trans atomic_328_380.toFin)
theorem q_3_101 : ¬ FinImplies Eq3 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_102 : ¬ FinImplies Eq3 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_3_103 : ¬ FinImplies Eq3 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq3 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_0 : FinImplies Eq4 Eq0 := ((((atomic_4_12.toFin.trans atomic_12_123.toFin).trans atomic_123_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_4_1 : ¬ FinImplies Eq4 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_2 : FinImplies Eq4 Eq2 := (atomic_4_272.toFin.trans atomic_272_2.toFin)
theorem q_4_3 : ¬ FinImplies Eq4 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_4 : FinImplies Eq4 Eq4 := fun _ _ _ h => h
theorem q_4_5 : FinImplies Eq4 Eq7 := ((atomic_4_12.toFin.trans atomic_12_123.toFin).trans atomic_123_7.toFin)
theorem q_4_6 : ¬ FinImplies Eq4 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_7 : FinImplies Eq4 Eq9 := ((atomic_4_12.toFin.trans atomic_12_161.toFin).trans atomic_161_9.toFin)
theorem q_4_8 : FinImplies Eq4 Eq12 := atomic_4_12.toFin
theorem q_4_9 : ¬ FinImplies Eq4 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_10 : FinImplies Eq4 Eq15 := ((atomic_4_12.toFin.trans atomic_12_137.toFin).trans atomic_137_15.toFin)
theorem q_4_11 : FinImplies Eq4 Eq22 := ((atomic_4_272.toFin.trans atomic_272_2.toFin).trans atomic_2_22.toFin)
theorem q_4_12 : FinImplies Eq4 Eq24 := (atomic_4_223.toFin.trans atomic_223_24.toFin)
theorem q_4_13 : ¬ FinImplies Eq4 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_14 : FinImplies Eq4 Eq27 := (atomic_4_237.toFin.trans atomic_237_27.toFin)
theorem q_4_15 : FinImplies Eq4 Eq30 := (atomic_4_223.toFin.trans atomic_223_30.toFin)
theorem q_4_16 : ¬ FinImplies Eq4 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_17 : FinImplies Eq4 Eq38 := (atomic_4_12.toFin.trans atomic_12_38.toFin)
theorem q_4_18 : ¬ FinImplies Eq4 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_19 : ¬ FinImplies Eq4 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_20 : ¬ FinImplies Eq4 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_21 : FinImplies Eq4 Eq46 := ((atomic_4_61.toFin.trans atomic_61_64.toFin).trans atomic_64_46.toFin)
theorem q_4_22 : ¬ FinImplies Eq4 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_23 : FinImplies Eq4 Eq48 := ((atomic_4_61.toFin.trans atomic_61_51.toFin).trans atomic_51_48.toFin)
theorem q_4_24 : FinImplies Eq4 Eq51 := (atomic_4_61.toFin.trans atomic_61_51.toFin)
theorem q_4_25 : ¬ FinImplies Eq4 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_26 : FinImplies Eq4 Eq54 := ((atomic_4_61.toFin.trans atomic_61_51.toFin).trans atomic_51_54.toFin)
theorem q_4_27 : FinImplies Eq4 Eq61 := atomic_4_61.toFin
theorem q_4_28 : ¬ FinImplies Eq4 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_29 : FinImplies Eq4 Eq64 := (atomic_4_61.toFin.trans atomic_61_64.toFin)
theorem q_4_30 : FinImplies Eq4 Eq71 := (atomic_4_61.toFin.trans atomic_61_71.toFin)
theorem q_4_31 : ¬ FinImplies Eq4 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_32 : FinImplies Eq4 Eq74 := (atomic_4_61.toFin.trans atomic_61_74.toFin)
theorem q_4_33 : FinImplies Eq4 Eq100 := (((atomic_4_12.toFin.trans atomic_12_161.toFin).trans atomic_161_9.toFin).trans atomic_9_100.toFin)
theorem q_4_34 : ¬ FinImplies Eq4 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_35 : FinImplies Eq4 Eq103 := (((atomic_4_12.toFin.trans atomic_12_137.toFin).trans atomic_137_165.toFin).trans atomic_165_103.toFin)
theorem q_4_36 : FinImplies Eq4 Eq116 := ((atomic_4_12.toFin.trans atomic_12_137.toFin).trans atomic_137_116.toFin)
theorem q_4_37 : ¬ FinImplies Eq4 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_38 : FinImplies Eq4 Eq123 := (atomic_4_12.toFin.trans atomic_12_123.toFin)
theorem q_4_39 : FinImplies Eq4 Eq137 := (atomic_4_12.toFin.trans atomic_12_137.toFin)
theorem q_4_40 : FinImplies Eq4 Eq158 := ((atomic_4_12.toFin.trans atomic_12_137.toFin).trans atomic_137_158.toFin)
theorem q_4_41 : ¬ FinImplies Eq4 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_42 : FinImplies Eq4 Eq161 := (atomic_4_12.toFin.trans atomic_12_161.toFin)
theorem q_4_43 : FinImplies Eq4 Eq165 := ((atomic_4_12.toFin.trans atomic_12_137.toFin).trans atomic_137_165.toFin)
theorem q_4_44 : ¬ FinImplies Eq4 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_45 : FinImplies Eq4 Eq202 := (((atomic_4_223.toFin.trans atomic_223_24.toFin).trans atomic_24_210.toFin).trans atomic_210_202.toFin)
theorem q_4_46 : FinImplies Eq4 Eq204 := ((atomic_4_223.toFin.trans atomic_223_24.toFin).trans atomic_24_204.toFin)
theorem q_4_47 : ¬ FinImplies Eq4 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_48 : FinImplies Eq4 Eq207 := ((atomic_4_223.toFin.trans atomic_223_24.toFin).trans atomic_24_207.toFin)
theorem q_4_49 : ¬ FinImplies Eq4 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_50 : FinImplies Eq4 Eq210 := ((atomic_4_223.toFin.trans atomic_223_24.toFin).trans atomic_24_210.toFin)
theorem q_4_51 : FinImplies Eq4 Eq217 := ((atomic_4_223.toFin.trans atomic_223_30.toFin).trans atomic_30_217.toFin)
theorem q_4_52 : FinImplies Eq4 Eq220 := (atomic_4_272.toFin.trans atomic_272_220.toFin)
theorem q_4_53 : FinImplies Eq4 Eq223 := atomic_4_223.toFin
theorem q_4_54 : FinImplies Eq4 Eq227 := (atomic_4_237.toFin.trans atomic_237_227.toFin)
theorem q_4_55 : FinImplies Eq4 Eq230 := ((atomic_4_223.toFin.trans atomic_223_30.toFin).trans atomic_30_230.toFin)
theorem q_4_56 : FinImplies Eq4 Eq237 := atomic_4_237.toFin
theorem q_4_57 : FinImplies Eq4 Eq256 := (atomic_4_265.toFin.trans atomic_265_256.toFin)
theorem q_4_58 : FinImplies Eq4 Eq259 := ((atomic_4_237.toFin.trans atomic_237_27.toFin).trans atomic_27_259.toFin)
theorem q_4_59 : FinImplies Eq4 Eq262 := ((atomic_4_265.toFin.trans atomic_265_256.toFin).trans atomic_256_262.toFin)
theorem q_4_60 : ¬ FinImplies Eq4 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_61 : FinImplies Eq4 Eq265 := atomic_4_265.toFin
theorem q_4_62 : FinImplies Eq4 Eq269 := ((atomic_4_237.toFin.trans atomic_237_27.toFin).trans atomic_27_269.toFin)
theorem q_4_63 : ¬ FinImplies Eq4 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_64 : FinImplies Eq4 Eq272 := atomic_4_272.toFin
theorem q_4_65 : FinImplies Eq4 Eq306 := (((atomic_4_223.toFin.trans atomic_223_24.toFin).trans atomic_24_308.toFin).trans atomic_308_306.toFin)
theorem q_4_66 : ¬ FinImplies Eq4 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_67 : FinImplies Eq4 Eq308 := ((atomic_4_223.toFin.trans atomic_223_24.toFin).trans atomic_24_308.toFin)
theorem q_4_68 : ¬ FinImplies Eq4 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_69 : ¬ FinImplies Eq4 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_70 : FinImplies Eq4 Eq311 := (atomic_4_223.toFin.trans atomic_223_311.toFin)
theorem q_4_71 : ¬ FinImplies Eq4 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_72 : ¬ FinImplies Eq4 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_73 : FinImplies Eq4 Eq314 := ((atomic_4_335.toFin.trans atomic_335_317.toFin).trans atomic_317_314.toFin)
theorem q_4_74 : FinImplies Eq4 Eq317 := (atomic_4_335.toFin.trans atomic_335_317.toFin)
theorem q_4_75 : FinImplies Eq4 Eq322 := ((atomic_4_223.toFin.trans atomic_223_24.toFin).trans atomic_24_322.toFin)
theorem q_4_76 : ¬ FinImplies Eq4 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_77 : FinImplies Eq4 Eq325 := ((atomic_4_265.toFin.trans atomic_265_328.toFin).trans atomic_328_325.toFin)
theorem q_4_78 : ¬ FinImplies Eq4 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_79 : FinImplies Eq4 Eq328 := (atomic_4_265.toFin.trans atomic_265_328.toFin)
theorem q_4_80 : ¬ FinImplies Eq4 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_81 : FinImplies Eq4 Eq332 := (atomic_4_335.toFin.trans atomic_335_332.toFin)
theorem q_4_82 : ¬ FinImplies Eq4 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_83 : FinImplies Eq4 Eq335 := atomic_4_335.toFin
theorem q_4_84 : FinImplies Eq4 Eq358 := (((atomic_4_12.toFin.trans atomic_12_123.toFin).trans atomic_123_7.toFin).trans atomic_7_358.toFin)
theorem q_4_85 : ¬ FinImplies Eq4 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_86 : FinImplies Eq4 Eq360 := ((atomic_4_61.toFin.trans atomic_61_51.toFin).trans atomic_51_360.toFin)
theorem q_4_87 : ¬ FinImplies Eq4 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_88 : ¬ FinImplies Eq4 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_89 : FinImplies Eq4 Eq363 := (((atomic_4_12.toFin.trans atomic_12_38.toFin).trans atomic_38_369.toFin).trans atomic_369_363.toFin)
theorem q_4_90 : ¬ FinImplies Eq4 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_91 : ¬ FinImplies Eq4 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_92 : FinImplies Eq4 Eq366 := (((atomic_4_12.toFin.trans atomic_12_38.toFin).trans atomic_38_369.toFin).trans atomic_369_366.toFin)
theorem q_4_93 : ¬ FinImplies Eq4 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_94 : FinImplies Eq4 Eq369 := ((atomic_4_12.toFin.trans atomic_12_38.toFin).trans atomic_38_369.toFin)
theorem q_4_95 : ¬ FinImplies Eq4 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_4_96 : ¬ FinImplies Eq4 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_97 : FinImplies Eq4 Eq374 := ((atomic_4_12.toFin.trans atomic_12_123.toFin).trans atomic_123_374.toFin)
theorem q_4_98 : FinImplies Eq4 Eq377 := ((atomic_4_61.toFin.trans atomic_61_51.toFin).trans atomic_51_377.toFin)
theorem q_4_99 : ¬ FinImplies Eq4 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_100 : FinImplies Eq4 Eq380 := ((atomic_4_12.toFin.trans atomic_12_38.toFin).trans atomic_38_380.toFin)
theorem q_4_101 : ¬ FinImplies Eq4 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq4 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_4_102 : FinImplies Eq4 Eq384 := ((atomic_4_335.toFin.trans atomic_335_332.toFin).trans atomic_332_384.toFin)
theorem q_4_103 : FinImplies Eq4 Eq394 := ((atomic_4_12.toFin.trans atomic_12_38.toFin).trans atomic_38_394.toFin)
theorem q_5_0 : FinImplies Eq7 Eq0 := (atomic_7_358.toFin.trans atomic_358_0.toFin)
theorem q_5_1 : ¬ FinImplies Eq7 Eq1 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_2 : ¬ FinImplies Eq7 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq7 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_3 : ¬ FinImplies Eq7 Eq3 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_4 : ¬ FinImplies Eq7 Eq4 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_5 : FinImplies Eq7 Eq7 := fun _ _ _ h => h
theorem q_5_6 : ¬ FinImplies Eq7 Eq8 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_7 : ¬ FinImplies Eq7 Eq9 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_8 : ¬ FinImplies Eq7 Eq12 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_9 : ¬ FinImplies Eq7 Eq13 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_10 : ¬ FinImplies Eq7 Eq15 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_11 : ¬ FinImplies Eq7 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq7 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_12 : ¬ FinImplies Eq7 Eq24 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_13 : ¬ FinImplies Eq7 Eq25 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_14 : ¬ FinImplies Eq7 Eq27 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_15 : ¬ FinImplies Eq7 Eq30 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_16 : ¬ FinImplies Eq7 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_17 : ¬ FinImplies Eq7 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_18 : ¬ FinImplies Eq7 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_19 : ¬ FinImplies Eq7 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_20 : ¬ FinImplies Eq7 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_21 : ¬ FinImplies Eq7 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq7 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_22 : ¬ FinImplies Eq7 Eq47 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_23 : ¬ FinImplies Eq7 Eq48 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_24 : ¬ FinImplies Eq7 Eq51 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_25 : ¬ FinImplies Eq7 Eq52 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_26 : ¬ FinImplies Eq7 Eq54 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_27 : ¬ FinImplies Eq7 Eq61 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_28 : ¬ FinImplies Eq7 Eq62 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_29 : ¬ FinImplies Eq7 Eq64 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_30 : ¬ FinImplies Eq7 Eq71 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_31 : ¬ FinImplies Eq7 Eq72 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_32 : ¬ FinImplies Eq7 Eq74 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_33 : ¬ FinImplies Eq7 Eq100 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_34 : ¬ FinImplies Eq7 Eq101 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_35 : ¬ FinImplies Eq7 Eq103 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_36 : ¬ FinImplies Eq7 Eq116 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_37 : ¬ FinImplies Eq7 Eq117 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_38 : ¬ FinImplies Eq7 Eq123 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_39 : ¬ FinImplies Eq7 Eq137 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_40 : ¬ FinImplies Eq7 Eq158 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_41 : ¬ FinImplies Eq7 Eq160 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_42 : ¬ FinImplies Eq7 Eq161 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_43 : ¬ FinImplies Eq7 Eq165 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_44 : ¬ FinImplies Eq7 Eq166 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_45 : ¬ FinImplies Eq7 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq7 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_46 : ¬ FinImplies Eq7 Eq204 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_47 : ¬ FinImplies Eq7 Eq205 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_48 : ¬ FinImplies Eq7 Eq207 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_49 : ¬ FinImplies Eq7 Eq208 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_50 : ¬ FinImplies Eq7 Eq210 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_51 : ¬ FinImplies Eq7 Eq217 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_52 : ¬ FinImplies Eq7 Eq220 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_53 : ¬ FinImplies Eq7 Eq223 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_54 : ¬ FinImplies Eq7 Eq227 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_55 : ¬ FinImplies Eq7 Eq230 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_56 : ¬ FinImplies Eq7 Eq237 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_57 : ¬ FinImplies Eq7 Eq256 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_58 : ¬ FinImplies Eq7 Eq259 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_59 : ¬ FinImplies Eq7 Eq262 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_60 : ¬ FinImplies Eq7 Eq263 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_61 : ¬ FinImplies Eq7 Eq265 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_62 : ¬ FinImplies Eq7 Eq269 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_63 : ¬ FinImplies Eq7 Eq270 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_64 : ¬ FinImplies Eq7 Eq272 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_65 : ¬ FinImplies Eq7 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq7 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_66 : ¬ FinImplies Eq7 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_67 : ¬ FinImplies Eq7 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_68 : ¬ FinImplies Eq7 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_69 : ¬ FinImplies Eq7 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_70 : ¬ FinImplies Eq7 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_71 : ¬ FinImplies Eq7 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_72 : ¬ FinImplies Eq7 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_73 : ¬ FinImplies Eq7 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_74 : ¬ FinImplies Eq7 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_75 : ¬ FinImplies Eq7 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq7 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_76 : ¬ FinImplies Eq7 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_77 : ¬ FinImplies Eq7 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq7 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_78 : ¬ FinImplies Eq7 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_79 : ¬ FinImplies Eq7 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_80 : ¬ FinImplies Eq7 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_81 : ¬ FinImplies Eq7 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_82 : ¬ FinImplies Eq7 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_83 : ¬ FinImplies Eq7 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_84 : FinImplies Eq7 Eq358 := atomic_7_358.toFin
theorem q_5_85 : ¬ FinImplies Eq7 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_86 : ¬ FinImplies Eq7 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_87 : ¬ FinImplies Eq7 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_88 : ¬ FinImplies Eq7 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_89 : ¬ FinImplies Eq7 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_90 : ¬ FinImplies Eq7 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_91 : ¬ FinImplies Eq7 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_92 : ¬ FinImplies Eq7 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_93 : ¬ FinImplies Eq7 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_94 : ¬ FinImplies Eq7 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_95 : ¬ FinImplies Eq7 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_96 : ¬ FinImplies Eq7 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_97 : ¬ FinImplies Eq7 Eq374 := by
  intro h; have hb := @h 5 model25Magma model25_isShelf model25_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_98 : ¬ FinImplies Eq7 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_99 : ¬ FinImplies Eq7 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_100 : ¬ FinImplies Eq7 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_5_101 : ¬ FinImplies Eq7 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_102 : ¬ FinImplies Eq7 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq7 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_5_103 : ¬ FinImplies Eq7 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq7 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_0 : FinImplies Eq8 Eq0 := (((atomic_8_48.toFin.trans atomic_48_46.toFin).trans atomic_46_358.toFin).trans atomic_358_0.toFin)
theorem q_6_1 : ¬ FinImplies Eq8 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_2 : FinImplies Eq8 Eq2 := (atomic_8_47.toFin.trans atomic_47_2.toFin)
theorem q_6_3 : ¬ FinImplies Eq8 Eq3 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_4 : ¬ FinImplies Eq8 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_5 : FinImplies Eq8 Eq7 := (atomic_8_100.toFin.trans atomic_100_7.toFin)
theorem q_6_6 : FinImplies Eq8 Eq8 := fun _ _ _ h => h
theorem q_6_7 : ¬ FinImplies Eq8 Eq9 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_8 : ¬ FinImplies Eq8 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_9 : ¬ FinImplies Eq8 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_10 : ¬ FinImplies Eq8 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_11 : FinImplies Eq8 Eq22 := (atomic_8_204.toFin.trans atomic_204_22.toFin)
theorem q_6_12 : ¬ FinImplies Eq8 Eq24 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_13 : ¬ FinImplies Eq8 Eq25 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_14 : ¬ FinImplies Eq8 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_15 : ¬ FinImplies Eq8 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_16 : ¬ FinImplies Eq8 Eq37 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_17 : ¬ FinImplies Eq8 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_18 : ¬ FinImplies Eq8 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_19 : ¬ FinImplies Eq8 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_20 : ¬ FinImplies Eq8 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_21 : FinImplies Eq8 Eq46 := (atomic_8_48.toFin.trans atomic_48_46.toFin)
theorem q_6_22 : FinImplies Eq8 Eq47 := atomic_8_47.toFin
theorem q_6_23 : FinImplies Eq8 Eq48 := atomic_8_48.toFin
theorem q_6_24 : ¬ FinImplies Eq8 Eq51 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_25 : ¬ FinImplies Eq8 Eq52 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_26 : ¬ FinImplies Eq8 Eq54 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_27 : ¬ FinImplies Eq8 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_28 : ¬ FinImplies Eq8 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_29 : ¬ FinImplies Eq8 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_30 : ¬ FinImplies Eq8 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_31 : ¬ FinImplies Eq8 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_32 : ¬ FinImplies Eq8 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_33 : FinImplies Eq8 Eq100 := atomic_8_100.toFin
theorem q_6_34 : FinImplies Eq8 Eq101 := atomic_8_101.toFin
theorem q_6_35 : ¬ FinImplies Eq8 Eq103 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_36 : ¬ FinImplies Eq8 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_37 : ¬ FinImplies Eq8 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_38 : ¬ FinImplies Eq8 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_39 : ¬ FinImplies Eq8 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_40 : ¬ FinImplies Eq8 Eq158 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_41 : ¬ FinImplies Eq8 Eq160 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_42 : ¬ FinImplies Eq8 Eq161 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_43 : ¬ FinImplies Eq8 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_44 : ¬ FinImplies Eq8 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_45 : FinImplies Eq8 Eq202 := ((atomic_8_204.toFin.trans atomic_204_22.toFin).trans atomic_22_202.toFin)
theorem q_6_46 : FinImplies Eq8 Eq204 := atomic_8_204.toFin
theorem q_6_47 : ¬ FinImplies Eq8 Eq205 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_48 : ¬ FinImplies Eq8 Eq207 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_49 : ¬ FinImplies Eq8 Eq208 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_50 : ¬ FinImplies Eq8 Eq210 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_51 : ¬ FinImplies Eq8 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_52 : ¬ FinImplies Eq8 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_53 : ¬ FinImplies Eq8 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_54 : ¬ FinImplies Eq8 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_55 : ¬ FinImplies Eq8 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_56 : ¬ FinImplies Eq8 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_57 : ¬ FinImplies Eq8 Eq256 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_58 : ¬ FinImplies Eq8 Eq259 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_59 : ¬ FinImplies Eq8 Eq262 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_60 : ¬ FinImplies Eq8 Eq263 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_61 : ¬ FinImplies Eq8 Eq265 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_62 : ¬ FinImplies Eq8 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_63 : ¬ FinImplies Eq8 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_64 : ¬ FinImplies Eq8 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_65 : FinImplies Eq8 Eq306 := ((atomic_8_204.toFin.trans atomic_204_22.toFin).trans atomic_22_306.toFin)
theorem q_6_66 : FinImplies Eq8 Eq307 := (atomic_8_326.toFin.trans atomic_326_307.toFin)
theorem q_6_67 : ¬ FinImplies Eq8 Eq308 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_68 : ¬ FinImplies Eq8 Eq309 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_69 : ¬ FinImplies Eq8 Eq310 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_70 : ¬ FinImplies Eq8 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_71 : ¬ FinImplies Eq8 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_72 : ¬ FinImplies Eq8 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_73 : ¬ FinImplies Eq8 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_74 : ¬ FinImplies Eq8 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_75 : ¬ FinImplies Eq8 Eq322 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_76 : FinImplies Eq8 Eq324 := (atomic_8_326.toFin.trans atomic_326_324.toFin)
theorem q_6_77 : FinImplies Eq8 Eq325 := ((atomic_8_47.toFin.trans atomic_47_2.toFin).trans atomic_2_325.toFin)
theorem q_6_78 : FinImplies Eq8 Eq326 := atomic_8_326.toFin
theorem q_6_79 : ¬ FinImplies Eq8 Eq328 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_80 : ¬ FinImplies Eq8 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_81 : ¬ FinImplies Eq8 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_82 : ¬ FinImplies Eq8 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_83 : ¬ FinImplies Eq8 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_84 : FinImplies Eq8 Eq358 := ((atomic_8_48.toFin.trans atomic_48_46.toFin).trans atomic_46_358.toFin)
theorem q_6_85 : ¬ FinImplies Eq8 Eq359 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_86 : ¬ FinImplies Eq8 Eq360 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_87 : ¬ FinImplies Eq8 Eq361 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_88 : ¬ FinImplies Eq8 Eq362 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_89 : ¬ FinImplies Eq8 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_90 : ¬ FinImplies Eq8 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_91 : ¬ FinImplies Eq8 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_92 : ¬ FinImplies Eq8 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_93 : ¬ FinImplies Eq8 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_94 : ¬ FinImplies Eq8 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_95 : ¬ FinImplies Eq8 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_96 : ¬ FinImplies Eq8 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_97 : FinImplies Eq8 Eq374 := ((atomic_8_47.toFin.trans atomic_47_2.toFin).trans atomic_2_374.toFin)
theorem q_6_98 : ¬ FinImplies Eq8 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq8 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_6_99 : ¬ FinImplies Eq8 Eq378 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_100 : ¬ FinImplies Eq8 Eq380 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq8 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_6_101 : ¬ FinImplies Eq8 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_102 : ¬ FinImplies Eq8 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_6_103 : ¬ FinImplies Eq8 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq8 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_0 (cj : Fin 104) : Bool :=
  if cj.val < 52 then
    if cj.val < 26 then
      if cj.val < 13 then
        if cj.val < 6 then
          if cj.val < 3 then
            if cj.val < 1 then
              true
            else
              if cj.val < 2 then
                false
              else
                false
          else
            if cj.val < 4 then
              false
            else
              if cj.val < 5 then
                false
              else
                false
        else
          if cj.val < 9 then
            if cj.val < 7 then
              false
            else
              if cj.val < 8 then
                false
              else
                false
          else
            if cj.val < 11 then
              if cj.val < 10 then
                false
              else
                false
            else
              if cj.val < 12 then
                false
              else
                false
      else
        if cj.val < 19 then
          if cj.val < 16 then
            if cj.val < 14 then
              false
            else
              if cj.val < 15 then
                false
              else
                false
          else
            if cj.val < 17 then
              false
            else
              if cj.val < 18 then
                false
              else
                false
        else
          if cj.val < 22 then
            if cj.val < 20 then
              false
            else
              if cj.val < 21 then
                false
              else
                false
          else
            if cj.val < 24 then
              if cj.val < 23 then
                false
              else
                false
            else
              if cj.val < 25 then
                false
              else
                false
    else
      if cj.val < 39 then
        if cj.val < 32 then
          if cj.val < 29 then
            if cj.val < 27 then
              false
            else
              if cj.val < 28 then
                false
              else
                false
          else
            if cj.val < 30 then
              false
            else
              if cj.val < 31 then
                false
              else
                false
        else
          if cj.val < 35 then
            if cj.val < 33 then
              false
            else
              if cj.val < 34 then
                false
              else
                false
          else
            if cj.val < 37 then
              if cj.val < 36 then
                false
              else
                false
            else
              if cj.val < 38 then
                false
              else
                false
      else
        if cj.val < 45 then
          if cj.val < 42 then
            if cj.val < 40 then
              false
            else
              if cj.val < 41 then
                false
              else
                false
          else
            if cj.val < 43 then
              false
            else
              if cj.val < 44 then
                false
              else
                false
        else
          if cj.val < 48 then
            if cj.val < 46 then
              false
            else
              if cj.val < 47 then
                false
              else
                false
          else
            if cj.val < 50 then
              if cj.val < 49 then
                false
              else
                false
            else
              if cj.val < 51 then
                false
              else
                false
  else
    if cj.val < 78 then
      if cj.val < 65 then
        if cj.val < 58 then
          if cj.val < 55 then
            if cj.val < 53 then
              false
            else
              if cj.val < 54 then
                false
              else
                false
          else
            if cj.val < 56 then
              false
            else
              if cj.val < 57 then
                false
              else
                false
        else
          if cj.val < 61 then
            if cj.val < 59 then
              false
            else
              if cj.val < 60 then
                false
              else
                false
          else
            if cj.val < 63 then
              if cj.val < 62 then
                false
              else
                false
            else
              if cj.val < 64 then
                false
              else
                false
      else
        if cj.val < 71 then
          if cj.val < 68 then
            if cj.val < 66 then
              false
            else
              if cj.val < 67 then
                false
              else
                false
          else
            if cj.val < 69 then
              false
            else
              if cj.val < 70 then
                false
              else
                false
        else
          if cj.val < 74 then
            if cj.val < 72 then
              false
            else
              if cj.val < 73 then
                false
              else
                false
          else
            if cj.val < 76 then
              if cj.val < 75 then
                false
              else
                false
            else
              if cj.val < 77 then
                false
              else
                false
    else
      if cj.val < 91 then
        if cj.val < 84 then
          if cj.val < 81 then
            if cj.val < 79 then
              false
            else
              if cj.val < 80 then
                false
              else
                false
          else
            if cj.val < 82 then
              false
            else
              if cj.val < 83 then
                false
              else
                false
        else
          if cj.val < 87 then
            if cj.val < 85 then
              false
            else
              if cj.val < 86 then
                false
              else
                false
          else
            if cj.val < 89 then
              if cj.val < 88 then
                false
              else
                false
            else
              if cj.val < 90 then
                false
              else
                false
      else
        if cj.val < 97 then
          if cj.val < 94 then
            if cj.val < 92 then
              false
            else
              if cj.val < 93 then
                false
              else
                false
          else
            if cj.val < 95 then
              false
            else
              if cj.val < 96 then
                false
              else
                false
        else
          if cj.val < 100 then
            if cj.val < 98 then
              false
            else
              if cj.val < 99 then
                false
              else
                false
          else
            if cj.val < 102 then
              if cj.val < 101 then
                false
              else
                false
            else
              if cj.val < 103 then
                false
              else
                false

def qRowBool_1 (cj : Fin 104) : Bool :=
  if cj.val < 52 then
    if cj.val < 26 then
      if cj.val < 13 then
        if cj.val < 6 then
          if cj.val < 3 then
            if cj.val < 1 then
              true
            else
              if cj.val < 2 then
                true
              else
                true
          else
            if cj.val < 4 then
              true
            else
              if cj.val < 5 then
                true
              else
                true
        else
          if cj.val < 9 then
            if cj.val < 7 then
              true
            else
              if cj.val < 8 then
                true
              else
                true
          else
            if cj.val < 11 then
              if cj.val < 10 then
                true
              else
                true
            else
              if cj.val < 12 then
                true
              else
                true
      else
        if cj.val < 19 then
          if cj.val < 16 then
            if cj.val < 14 then
              true
            else
              if cj.val < 15 then
                true
              else
                true
          else
            if cj.val < 17 then
              true
            else
              if cj.val < 18 then
                true
              else
                true
        else
          if cj.val < 22 then
            if cj.val < 20 then
              true
            else
              if cj.val < 21 then
                true
              else
                true
          else
            if cj.val < 24 then
              if cj.val < 23 then
                true
              else
                true
            else
              if cj.val < 25 then
                true
              else
                true
    else
      if cj.val < 39 then
        if cj.val < 32 then
          if cj.val < 29 then
            if cj.val < 27 then
              true
            else
              if cj.val < 28 then
                true
              else
                true
          else
            if cj.val < 30 then
              true
            else
              if cj.val < 31 then
                true
              else
                true
        else
          if cj.val < 35 then
            if cj.val < 33 then
              true
            else
              if cj.val < 34 then
                true
              else
                true
          else
            if cj.val < 37 then
              if cj.val < 36 then
                true
              else
                true
            else
              if cj.val < 38 then
                true
              else
                true
      else
        if cj.val < 45 then
          if cj.val < 42 then
            if cj.val < 40 then
              true
            else
              if cj.val < 41 then
                true
              else
                true
          else
            if cj.val < 43 then
              true
            else
              if cj.val < 44 then
                true
              else
                true
        else
          if cj.val < 48 then
            if cj.val < 46 then
              true
            else
              if cj.val < 47 then
                true
              else
                true
          else
            if cj.val < 50 then
              if cj.val < 49 then
                true
              else
                true
            else
              if cj.val < 51 then
                true
              else
                true
  else
    if cj.val < 78 then
      if cj.val < 65 then
        if cj.val < 58 then
          if cj.val < 55 then
            if cj.val < 53 then
              true
            else
              if cj.val < 54 then
                true
              else
                true
          else
            if cj.val < 56 then
              true
            else
              if cj.val < 57 then
                true
              else
                true
        else
          if cj.val < 61 then
            if cj.val < 59 then
              true
            else
              if cj.val < 60 then
                true
              else
                true
          else
            if cj.val < 63 then
              if cj.val < 62 then
                true
              else
                true
            else
              if cj.val < 64 then
                true
              else
                true
      else
        if cj.val < 71 then
          if cj.val < 68 then
            if cj.val < 66 then
              true
            else
              if cj.val < 67 then
                true
              else
                true
          else
            if cj.val < 69 then
              true
            else
              if cj.val < 70 then
                true
              else
                true
        else
          if cj.val < 74 then
            if cj.val < 72 then
              true
            else
              if cj.val < 73 then
                true
              else
                true
          else
            if cj.val < 76 then
              if cj.val < 75 then
                true
              else
                true
            else
              if cj.val < 77 then
                true
              else
                true
    else
      if cj.val < 91 then
        if cj.val < 84 then
          if cj.val < 81 then
            if cj.val < 79 then
              true
            else
              if cj.val < 80 then
                true
              else
                true
          else
            if cj.val < 82 then
              true
            else
              if cj.val < 83 then
                true
              else
                true
        else
          if cj.val < 87 then
            if cj.val < 85 then
              true
            else
              if cj.val < 86 then
                true
              else
                true
          else
            if cj.val < 89 then
              if cj.val < 88 then
                true
              else
                true
            else
              if cj.val < 90 then
                true
              else
                true
      else
        if cj.val < 97 then
          if cj.val < 94 then
            if cj.val < 92 then
              true
            else
              if cj.val < 93 then
                true
              else
                true
          else
            if cj.val < 95 then
              true
            else
              if cj.val < 96 then
                true
              else
                true
        else
          if cj.val < 100 then
            if cj.val < 98 then
              true
            else
              if cj.val < 99 then
                true
              else
                true
          else
            if cj.val < 102 then
              if cj.val < 101 then
                true
              else
                true
            else
              if cj.val < 103 then
                true
              else
                true

def qRowBool_2 (cj : Fin 104) : Bool :=
  if cj.val < 52 then
    if cj.val < 26 then
      if cj.val < 13 then
        if cj.val < 6 then
          if cj.val < 3 then
            if cj.val < 1 then
              true
            else
              if cj.val < 2 then
                false
              else
                true
          else
            if cj.val < 4 then
              false
            else
              if cj.val < 5 then
                false
              else
                true
        else
          if cj.val < 9 then
            if cj.val < 7 then
              false
            else
              if cj.val < 8 then
                false
              else
                false
          else
            if cj.val < 11 then
              if cj.val < 10 then
                false
              else
                false
            else
              if cj.val < 12 then
                true
              else
                false
      else
        if cj.val < 19 then
          if cj.val < 16 then
            if cj.val < 14 then
              false
            else
              if cj.val < 15 then
                false
              else
                false
          else
            if cj.val < 17 then
              false
            else
              if cj.val < 18 then
                false
              else
                false
        else
          if cj.val < 22 then
            if cj.val < 20 then
              false
            else
              if cj.val < 21 then
                false
              else
                true
          else
            if cj.val < 24 then
              if cj.val < 23 then
                false
              else
                false
            else
              if cj.val < 25 then
                false
              else
                false
    else
      if cj.val < 39 then
        if cj.val < 32 then
          if cj.val < 29 then
            if cj.val < 27 then
              false
            else
              if cj.val < 28 then
                false
              else
                false
          else
            if cj.val < 30 then
              false
            else
              if cj.val < 31 then
                false
              else
                false
        else
          if cj.val < 35 then
            if cj.val < 33 then
              false
            else
              if cj.val < 34 then
                false
              else
                false
          else
            if cj.val < 37 then
              if cj.val < 36 then
                false
              else
                false
            else
              if cj.val < 38 then
                false
              else
                false
      else
        if cj.val < 45 then
          if cj.val < 42 then
            if cj.val < 40 then
              false
            else
              if cj.val < 41 then
                false
              else
                false
          else
            if cj.val < 43 then
              false
            else
              if cj.val < 44 then
                false
              else
                false
        else
          if cj.val < 48 then
            if cj.val < 46 then
              true
            else
              if cj.val < 47 then
                false
              else
                false
          else
            if cj.val < 50 then
              if cj.val < 49 then
                false
              else
                false
            else
              if cj.val < 51 then
                false
              else
                false
  else
    if cj.val < 78 then
      if cj.val < 65 then
        if cj.val < 58 then
          if cj.val < 55 then
            if cj.val < 53 then
              false
            else
              if cj.val < 54 then
                false
              else
                false
          else
            if cj.val < 56 then
              false
            else
              if cj.val < 57 then
                false
              else
                false
        else
          if cj.val < 61 then
            if cj.val < 59 then
              false
            else
              if cj.val < 60 then
                false
              else
                false
          else
            if cj.val < 63 then
              if cj.val < 62 then
                false
              else
                false
            else
              if cj.val < 64 then
                false
              else
                false
      else
        if cj.val < 71 then
          if cj.val < 68 then
            if cj.val < 66 then
              true
            else
              if cj.val < 67 then
                false
              else
                false
          else
            if cj.val < 69 then
              false
            else
              if cj.val < 70 then
                false
              else
                false
        else
          if cj.val < 74 then
            if cj.val < 72 then
              false
            else
              if cj.val < 73 then
                false
              else
                false
          else
            if cj.val < 76 then
              if cj.val < 75 then
                false
              else
                false
            else
              if cj.val < 77 then
                false
              else
                true
    else
      if cj.val < 91 then
        if cj.val < 84 then
          if cj.val < 81 then
            if cj.val < 79 then
              false
            else
              if cj.val < 80 then
                false
              else
                false
          else
            if cj.val < 82 then
              false
            else
              if cj.val < 83 then
                false
              else
                false
        else
          if cj.val < 87 then
            if cj.val < 85 then
              true
            else
              if cj.val < 86 then
                false
              else
                false
          else
            if cj.val < 89 then
              if cj.val < 88 then
                false
              else
                false
            else
              if cj.val < 90 then
                false
              else
                false
      else
        if cj.val < 97 then
          if cj.val < 94 then
            if cj.val < 92 then
              false
            else
              if cj.val < 93 then
                false
              else
                false
          else
            if cj.val < 95 then
              false
            else
              if cj.val < 96 then
                false
              else
                false
        else
          if cj.val < 100 then
            if cj.val < 98 then
              true
            else
              if cj.val < 99 then
                false
              else
                false
          else
            if cj.val < 102 then
              if cj.val < 101 then
                false
              else
                false
            else
              if cj.val < 103 then
                false
              else
                false

def qRowBool_3 (cj : Fin 104) : Bool :=
  if cj.val < 52 then
    if cj.val < 26 then
      if cj.val < 13 then
        if cj.val < 6 then
          if cj.val < 3 then
            if cj.val < 1 then
              true
            else
              if cj.val < 2 then
                false
              else
                true
          else
            if cj.val < 4 then
              true
            else
              if cj.val < 5 then
                false
              else
                true
        else
          if cj.val < 9 then
            if cj.val < 7 then
              true
            else
              if cj.val < 8 then
                true
              else
                false
          else
            if cj.val < 11 then
              if cj.val < 10 then
                false
              else
                false
            else
              if cj.val < 12 then
                true
              else
                true
      else
        if cj.val < 19 then
          if cj.val < 16 then
            if cj.val < 14 then
              true
            else
              if cj.val < 15 then
                false
              else
                false
          else
            if cj.val < 17 then
              true
            else
              if cj.val < 18 then
                false
              else
                false
        else
          if cj.val < 22 then
            if cj.val < 20 then
              false
            else
              if cj.val < 21 then
                false
              else
                true
          else
            if cj.val < 24 then
              if cj.val < 23 then
                true
              else
                true
            else
              if cj.val < 25 then
                true
              else
                true
    else
      if cj.val < 39 then
        if cj.val < 32 then
          if cj.val < 29 then
            if cj.val < 27 then
              true
            else
              if cj.val < 28 then
                false
              else
                false
          else
            if cj.val < 30 then
              false
            else
              if cj.val < 31 then
                false
              else
                false
        else
          if cj.val < 35 then
            if cj.val < 33 then
              false
            else
              if cj.val < 34 then
                true
              else
                true
          else
            if cj.val < 37 then
              if cj.val < 36 then
                true
              else
                false
            else
              if cj.val < 38 then
                false
              else
                false
      else
        if cj.val < 45 then
          if cj.val < 42 then
            if cj.val < 40 then
              false
            else
              if cj.val < 41 then
                true
              else
                true
          else
            if cj.val < 43 then
              true
            else
              if cj.val < 44 then
                false
              else
                false
        else
          if cj.val < 48 then
            if cj.val < 46 then
              true
            else
              if cj.val < 47 then
                true
              else
                true
          else
            if cj.val < 50 then
              if cj.val < 49 then
                true
              else
                true
            else
              if cj.val < 51 then
                true
              else
                false
  else
    if cj.val < 78 then
      if cj.val < 65 then
        if cj.val < 58 then
          if cj.val < 55 then
            if cj.val < 53 then
              false
            else
              if cj.val < 54 then
                false
              else
                false
          else
            if cj.val < 56 then
              false
            else
              if cj.val < 57 then
                false
              else
                true
        else
          if cj.val < 61 then
            if cj.val < 59 then
              true
            else
              if cj.val < 60 then
                true
              else
                true
          else
            if cj.val < 63 then
              if cj.val < 62 then
                true
              else
                false
            else
              if cj.val < 64 then
                false
              else
                false
      else
        if cj.val < 71 then
          if cj.val < 68 then
            if cj.val < 66 then
              true
            else
              if cj.val < 67 then
                true
              else
                true
          else
            if cj.val < 69 then
              true
            else
              if cj.val < 70 then
                true
              else
                false
        else
          if cj.val < 74 then
            if cj.val < 72 then
              false
            else
              if cj.val < 73 then
                false
              else
                false
          else
            if cj.val < 76 then
              if cj.val < 75 then
                false
              else
                true
            else
              if cj.val < 77 then
                true
              else
                true
    else
      if cj.val < 91 then
        if cj.val < 84 then
          if cj.val < 81 then
            if cj.val < 79 then
              true
            else
              if cj.val < 80 then
                true
              else
                false
          else
            if cj.val < 82 then
              false
            else
              if cj.val < 83 then
                false
              else
                false
        else
          if cj.val < 87 then
            if cj.val < 85 then
              true
            else
              if cj.val < 86 then
                true
              else
                true
          else
            if cj.val < 89 then
              if cj.val < 88 then
                true
              else
                true
            else
              if cj.val < 90 then
                false
              else
                false
      else
        if cj.val < 97 then
          if cj.val < 94 then
            if cj.val < 92 then
              false
            else
              if cj.val < 93 then
                false
              else
                false
          else
            if cj.val < 95 then
              false
            else
              if cj.val < 96 then
                false
              else
                false
        else
          if cj.val < 100 then
            if cj.val < 98 then
              true
            else
              if cj.val < 99 then
                true
              else
                true
          else
            if cj.val < 102 then
              if cj.val < 101 then
                true
              else
                false
            else
              if cj.val < 103 then
                false
              else
                false

def qRowBool_4 (cj : Fin 104) : Bool :=
  if cj.val < 52 then
    if cj.val < 26 then
      if cj.val < 13 then
        if cj.val < 6 then
          if cj.val < 3 then
            if cj.val < 1 then
              true
            else
              if cj.val < 2 then
                false
              else
                true
          else
            if cj.val < 4 then
              false
            else
              if cj.val < 5 then
                true
              else
                true
        else
          if cj.val < 9 then
            if cj.val < 7 then
              false
            else
              if cj.val < 8 then
                true
              else
                true
          else
            if cj.val < 11 then
              if cj.val < 10 then
                false
              else
                true
            else
              if cj.val < 12 then
                true
              else
                true
      else
        if cj.val < 19 then
          if cj.val < 16 then
            if cj.val < 14 then
              false
            else
              if cj.val < 15 then
                true
              else
                true
          else
            if cj.val < 17 then
              false
            else
              if cj.val < 18 then
                true
              else
                false
        else
          if cj.val < 22 then
            if cj.val < 20 then
              false
            else
              if cj.val < 21 then
                false
              else
                true
          else
            if cj.val < 24 then
              if cj.val < 23 then
                false
              else
                true
            else
              if cj.val < 25 then
                true
              else
                false
    else
      if cj.val < 39 then
        if cj.val < 32 then
          if cj.val < 29 then
            if cj.val < 27 then
              true
            else
              if cj.val < 28 then
                true
              else
                false
          else
            if cj.val < 30 then
              true
            else
              if cj.val < 31 then
                true
              else
                false
        else
          if cj.val < 35 then
            if cj.val < 33 then
              true
            else
              if cj.val < 34 then
                true
              else
                false
          else
            if cj.val < 37 then
              if cj.val < 36 then
                true
              else
                true
            else
              if cj.val < 38 then
                false
              else
                true
      else
        if cj.val < 45 then
          if cj.val < 42 then
            if cj.val < 40 then
              true
            else
              if cj.val < 41 then
                true
              else
                false
          else
            if cj.val < 43 then
              true
            else
              if cj.val < 44 then
                true
              else
                false
        else
          if cj.val < 48 then
            if cj.val < 46 then
              true
            else
              if cj.val < 47 then
                true
              else
                false
          else
            if cj.val < 50 then
              if cj.val < 49 then
                true
              else
                false
            else
              if cj.val < 51 then
                true
              else
                true
  else
    if cj.val < 78 then
      if cj.val < 65 then
        if cj.val < 58 then
          if cj.val < 55 then
            if cj.val < 53 then
              true
            else
              if cj.val < 54 then
                true
              else
                true
          else
            if cj.val < 56 then
              true
            else
              if cj.val < 57 then
                true
              else
                true
        else
          if cj.val < 61 then
            if cj.val < 59 then
              true
            else
              if cj.val < 60 then
                true
              else
                false
          else
            if cj.val < 63 then
              if cj.val < 62 then
                true
              else
                true
            else
              if cj.val < 64 then
                false
              else
                true
      else
        if cj.val < 71 then
          if cj.val < 68 then
            if cj.val < 66 then
              true
            else
              if cj.val < 67 then
                false
              else
                true
          else
            if cj.val < 69 then
              false
            else
              if cj.val < 70 then
                false
              else
                true
        else
          if cj.val < 74 then
            if cj.val < 72 then
              false
            else
              if cj.val < 73 then
                false
              else
                true
          else
            if cj.val < 76 then
              if cj.val < 75 then
                true
              else
                true
            else
              if cj.val < 77 then
                false
              else
                true
    else
      if cj.val < 91 then
        if cj.val < 84 then
          if cj.val < 81 then
            if cj.val < 79 then
              false
            else
              if cj.val < 80 then
                true
              else
                false
          else
            if cj.val < 82 then
              true
            else
              if cj.val < 83 then
                false
              else
                true
        else
          if cj.val < 87 then
            if cj.val < 85 then
              true
            else
              if cj.val < 86 then
                false
              else
                true
          else
            if cj.val < 89 then
              if cj.val < 88 then
                false
              else
                false
            else
              if cj.val < 90 then
                true
              else
                false
      else
        if cj.val < 97 then
          if cj.val < 94 then
            if cj.val < 92 then
              false
            else
              if cj.val < 93 then
                true
              else
                false
          else
            if cj.val < 95 then
              true
            else
              if cj.val < 96 then
                false
              else
                false
        else
          if cj.val < 100 then
            if cj.val < 98 then
              true
            else
              if cj.val < 99 then
                true
              else
                false
          else
            if cj.val < 102 then
              if cj.val < 101 then
                true
              else
                false
            else
              if cj.val < 103 then
                true
              else
                true

def qRowBool_5 (cj : Fin 104) : Bool :=
  if cj.val < 52 then
    if cj.val < 26 then
      if cj.val < 13 then
        if cj.val < 6 then
          if cj.val < 3 then
            if cj.val < 1 then
              true
            else
              if cj.val < 2 then
                false
              else
                false
          else
            if cj.val < 4 then
              false
            else
              if cj.val < 5 then
                false
              else
                true
        else
          if cj.val < 9 then
            if cj.val < 7 then
              false
            else
              if cj.val < 8 then
                false
              else
                false
          else
            if cj.val < 11 then
              if cj.val < 10 then
                false
              else
                false
            else
              if cj.val < 12 then
                false
              else
                false
      else
        if cj.val < 19 then
          if cj.val < 16 then
            if cj.val < 14 then
              false
            else
              if cj.val < 15 then
                false
              else
                false
          else
            if cj.val < 17 then
              false
            else
              if cj.val < 18 then
                false
              else
                false
        else
          if cj.val < 22 then
            if cj.val < 20 then
              false
            else
              if cj.val < 21 then
                false
              else
                false
          else
            if cj.val < 24 then
              if cj.val < 23 then
                false
              else
                false
            else
              if cj.val < 25 then
                false
              else
                false
    else
      if cj.val < 39 then
        if cj.val < 32 then
          if cj.val < 29 then
            if cj.val < 27 then
              false
            else
              if cj.val < 28 then
                false
              else
                false
          else
            if cj.val < 30 then
              false
            else
              if cj.val < 31 then
                false
              else
                false
        else
          if cj.val < 35 then
            if cj.val < 33 then
              false
            else
              if cj.val < 34 then
                false
              else
                false
          else
            if cj.val < 37 then
              if cj.val < 36 then
                false
              else
                false
            else
              if cj.val < 38 then
                false
              else
                false
      else
        if cj.val < 45 then
          if cj.val < 42 then
            if cj.val < 40 then
              false
            else
              if cj.val < 41 then
                false
              else
                false
          else
            if cj.val < 43 then
              false
            else
              if cj.val < 44 then
                false
              else
                false
        else
          if cj.val < 48 then
            if cj.val < 46 then
              false
            else
              if cj.val < 47 then
                false
              else
                false
          else
            if cj.val < 50 then
              if cj.val < 49 then
                false
              else
                false
            else
              if cj.val < 51 then
                false
              else
                false
  else
    if cj.val < 78 then
      if cj.val < 65 then
        if cj.val < 58 then
          if cj.val < 55 then
            if cj.val < 53 then
              false
            else
              if cj.val < 54 then
                false
              else
                false
          else
            if cj.val < 56 then
              false
            else
              if cj.val < 57 then
                false
              else
                false
        else
          if cj.val < 61 then
            if cj.val < 59 then
              false
            else
              if cj.val < 60 then
                false
              else
                false
          else
            if cj.val < 63 then
              if cj.val < 62 then
                false
              else
                false
            else
              if cj.val < 64 then
                false
              else
                false
      else
        if cj.val < 71 then
          if cj.val < 68 then
            if cj.val < 66 then
              false
            else
              if cj.val < 67 then
                false
              else
                false
          else
            if cj.val < 69 then
              false
            else
              if cj.val < 70 then
                false
              else
                false
        else
          if cj.val < 74 then
            if cj.val < 72 then
              false
            else
              if cj.val < 73 then
                false
              else
                false
          else
            if cj.val < 76 then
              if cj.val < 75 then
                false
              else
                false
            else
              if cj.val < 77 then
                false
              else
                false
    else
      if cj.val < 91 then
        if cj.val < 84 then
          if cj.val < 81 then
            if cj.val < 79 then
              false
            else
              if cj.val < 80 then
                false
              else
                false
          else
            if cj.val < 82 then
              false
            else
              if cj.val < 83 then
                false
              else
                false
        else
          if cj.val < 87 then
            if cj.val < 85 then
              true
            else
              if cj.val < 86 then
                false
              else
                false
          else
            if cj.val < 89 then
              if cj.val < 88 then
                false
              else
                false
            else
              if cj.val < 90 then
                false
              else
                false
      else
        if cj.val < 97 then
          if cj.val < 94 then
            if cj.val < 92 then
              false
            else
              if cj.val < 93 then
                false
              else
                false
          else
            if cj.val < 95 then
              false
            else
              if cj.val < 96 then
                false
              else
                false
        else
          if cj.val < 100 then
            if cj.val < 98 then
              false
            else
              if cj.val < 99 then
                false
              else
                false
          else
            if cj.val < 102 then
              if cj.val < 101 then
                false
              else
                false
            else
              if cj.val < 103 then
                false
              else
                false

def qRowBool_6 (cj : Fin 104) : Bool :=
  if cj.val < 52 then
    if cj.val < 26 then
      if cj.val < 13 then
        if cj.val < 6 then
          if cj.val < 3 then
            if cj.val < 1 then
              true
            else
              if cj.val < 2 then
                false
              else
                true
          else
            if cj.val < 4 then
              false
            else
              if cj.val < 5 then
                false
              else
                true
        else
          if cj.val < 9 then
            if cj.val < 7 then
              true
            else
              if cj.val < 8 then
                false
              else
                false
          else
            if cj.val < 11 then
              if cj.val < 10 then
                false
              else
                false
            else
              if cj.val < 12 then
                true
              else
                false
      else
        if cj.val < 19 then
          if cj.val < 16 then
            if cj.val < 14 then
              false
            else
              if cj.val < 15 then
                false
              else
                false
          else
            if cj.val < 17 then
              false
            else
              if cj.val < 18 then
                false
              else
                false
        else
          if cj.val < 22 then
            if cj.val < 20 then
              false
            else
              if cj.val < 21 then
                false
              else
                true
          else
            if cj.val < 24 then
              if cj.val < 23 then
                true
              else
                true
            else
              if cj.val < 25 then
                false
              else
                false
    else
      if cj.val < 39 then
        if cj.val < 32 then
          if cj.val < 29 then
            if cj.val < 27 then
              false
            else
              if cj.val < 28 then
                false
              else
                false
          else
            if cj.val < 30 then
              false
            else
              if cj.val < 31 then
                false
              else
                false
        else
          if cj.val < 35 then
            if cj.val < 33 then
              false
            else
              if cj.val < 34 then
                true
              else
                true
          else
            if cj.val < 37 then
              if cj.val < 36 then
                false
              else
                false
            else
              if cj.val < 38 then
                false
              else
                false
      else
        if cj.val < 45 then
          if cj.val < 42 then
            if cj.val < 40 then
              false
            else
              if cj.val < 41 then
                false
              else
                false
          else
            if cj.val < 43 then
              false
            else
              if cj.val < 44 then
                false
              else
                false
        else
          if cj.val < 48 then
            if cj.val < 46 then
              true
            else
              if cj.val < 47 then
                true
              else
                false
          else
            if cj.val < 50 then
              if cj.val < 49 then
                false
              else
                false
            else
              if cj.val < 51 then
                false
              else
                false
  else
    if cj.val < 78 then
      if cj.val < 65 then
        if cj.val < 58 then
          if cj.val < 55 then
            if cj.val < 53 then
              false
            else
              if cj.val < 54 then
                false
              else
                false
          else
            if cj.val < 56 then
              false
            else
              if cj.val < 57 then
                false
              else
                false
        else
          if cj.val < 61 then
            if cj.val < 59 then
              false
            else
              if cj.val < 60 then
                false
              else
                false
          else
            if cj.val < 63 then
              if cj.val < 62 then
                false
              else
                false
            else
              if cj.val < 64 then
                false
              else
                false
      else
        if cj.val < 71 then
          if cj.val < 68 then
            if cj.val < 66 then
              true
            else
              if cj.val < 67 then
                true
              else
                false
          else
            if cj.val < 69 then
              false
            else
              if cj.val < 70 then
                false
              else
                false
        else
          if cj.val < 74 then
            if cj.val < 72 then
              false
            else
              if cj.val < 73 then
                false
              else
                false
          else
            if cj.val < 76 then
              if cj.val < 75 then
                false
              else
                false
            else
              if cj.val < 77 then
                true
              else
                true
    else
      if cj.val < 91 then
        if cj.val < 84 then
          if cj.val < 81 then
            if cj.val < 79 then
              true
            else
              if cj.val < 80 then
                false
              else
                false
          else
            if cj.val < 82 then
              false
            else
              if cj.val < 83 then
                false
              else
                false
        else
          if cj.val < 87 then
            if cj.val < 85 then
              true
            else
              if cj.val < 86 then
                false
              else
                false
          else
            if cj.val < 89 then
              if cj.val < 88 then
                false
              else
                false
            else
              if cj.val < 90 then
                false
              else
                false
      else
        if cj.val < 97 then
          if cj.val < 94 then
            if cj.val < 92 then
              false
            else
              if cj.val < 93 then
                false
              else
                false
          else
            if cj.val < 95 then
              false
            else
              if cj.val < 96 then
                false
              else
                false
        else
          if cj.val < 100 then
            if cj.val < 98 then
              true
            else
              if cj.val < 99 then
                false
              else
                false
          else
            if cj.val < 102 then
              if cj.val < 101 then
                false
              else
                false
            else
              if cj.val < 103 then
                false
              else
                false

end

end SelfDistributive.QuotientMatrix
