module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 03 (classes 21..27, 728 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_21_0 : FinImplies Eq46 Eq0 := (atomic_46_358.toFin.trans atomic_358_0.toFin)
theorem q_21_1 : ¬ FinImplies Eq46 Eq1 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_2 : ¬ FinImplies Eq46 Eq2 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq46 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_3 : ¬ FinImplies Eq46 Eq3 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_4 : ¬ FinImplies Eq46 Eq4 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_5 : ¬ FinImplies Eq46 Eq7 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq46 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_6 : ¬ FinImplies Eq46 Eq8 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_7 : ¬ FinImplies Eq46 Eq9 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_8 : ¬ FinImplies Eq46 Eq12 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_9 : ¬ FinImplies Eq46 Eq13 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_10 : ¬ FinImplies Eq46 Eq15 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_11 : ¬ FinImplies Eq46 Eq22 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq46 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_12 : ¬ FinImplies Eq46 Eq24 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_13 : ¬ FinImplies Eq46 Eq25 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_14 : ¬ FinImplies Eq46 Eq27 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_15 : ¬ FinImplies Eq46 Eq30 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_16 : ¬ FinImplies Eq46 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_17 : ¬ FinImplies Eq46 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_18 : ¬ FinImplies Eq46 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_19 : ¬ FinImplies Eq46 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_20 : ¬ FinImplies Eq46 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_21 : FinImplies Eq46 Eq46 := fun _ _ _ h => h
theorem q_21_22 : ¬ FinImplies Eq46 Eq47 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_23 : ¬ FinImplies Eq46 Eq48 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_24 : ¬ FinImplies Eq46 Eq51 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_25 : ¬ FinImplies Eq46 Eq52 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_26 : ¬ FinImplies Eq46 Eq54 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_27 : ¬ FinImplies Eq46 Eq61 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_28 : ¬ FinImplies Eq46 Eq62 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_29 : ¬ FinImplies Eq46 Eq64 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_30 : ¬ FinImplies Eq46 Eq71 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_31 : ¬ FinImplies Eq46 Eq72 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_32 : ¬ FinImplies Eq46 Eq74 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_33 : ¬ FinImplies Eq46 Eq100 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_34 : ¬ FinImplies Eq46 Eq101 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_35 : ¬ FinImplies Eq46 Eq103 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_36 : ¬ FinImplies Eq46 Eq116 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_37 : ¬ FinImplies Eq46 Eq117 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_38 : ¬ FinImplies Eq46 Eq123 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_39 : ¬ FinImplies Eq46 Eq137 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_40 : ¬ FinImplies Eq46 Eq158 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_41 : ¬ FinImplies Eq46 Eq160 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_42 : ¬ FinImplies Eq46 Eq161 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_43 : ¬ FinImplies Eq46 Eq165 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_44 : ¬ FinImplies Eq46 Eq166 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_45 : ¬ FinImplies Eq46 Eq202 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq46 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_46 : ¬ FinImplies Eq46 Eq204 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_47 : ¬ FinImplies Eq46 Eq205 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_48 : ¬ FinImplies Eq46 Eq207 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_49 : ¬ FinImplies Eq46 Eq208 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_50 : ¬ FinImplies Eq46 Eq210 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_51 : ¬ FinImplies Eq46 Eq217 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_52 : ¬ FinImplies Eq46 Eq220 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_53 : ¬ FinImplies Eq46 Eq223 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_54 : ¬ FinImplies Eq46 Eq227 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_55 : ¬ FinImplies Eq46 Eq230 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_56 : ¬ FinImplies Eq46 Eq237 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_57 : ¬ FinImplies Eq46 Eq256 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_58 : ¬ FinImplies Eq46 Eq259 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_59 : ¬ FinImplies Eq46 Eq262 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_60 : ¬ FinImplies Eq46 Eq263 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_61 : ¬ FinImplies Eq46 Eq265 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_62 : ¬ FinImplies Eq46 Eq269 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_63 : ¬ FinImplies Eq46 Eq270 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_64 : ¬ FinImplies Eq46 Eq272 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_65 : ¬ FinImplies Eq46 Eq306 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq46 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_66 : ¬ FinImplies Eq46 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_67 : ¬ FinImplies Eq46 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_68 : ¬ FinImplies Eq46 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_69 : ¬ FinImplies Eq46 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_70 : ¬ FinImplies Eq46 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_71 : ¬ FinImplies Eq46 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_72 : ¬ FinImplies Eq46 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_73 : ¬ FinImplies Eq46 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_74 : ¬ FinImplies Eq46 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_75 : ¬ FinImplies Eq46 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_76 : ¬ FinImplies Eq46 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_77 : ¬ FinImplies Eq46 Eq325 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq46 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_78 : ¬ FinImplies Eq46 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_79 : ¬ FinImplies Eq46 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_80 : ¬ FinImplies Eq46 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_81 : ¬ FinImplies Eq46 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_82 : ¬ FinImplies Eq46 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_83 : ¬ FinImplies Eq46 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_84 : FinImplies Eq46 Eq358 := atomic_46_358.toFin
theorem q_21_85 : ¬ FinImplies Eq46 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_86 : ¬ FinImplies Eq46 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_87 : ¬ FinImplies Eq46 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_88 : ¬ FinImplies Eq46 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_89 : ¬ FinImplies Eq46 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_90 : ¬ FinImplies Eq46 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_91 : ¬ FinImplies Eq46 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_92 : ¬ FinImplies Eq46 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_93 : ¬ FinImplies Eq46 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_94 : ¬ FinImplies Eq46 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_95 : ¬ FinImplies Eq46 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_96 : ¬ FinImplies Eq46 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_97 : ¬ FinImplies Eq46 Eq374 := by
  intro h; have hb := @h 9 model35Magma model35_isShelf model35_sat_Eq46 ⟨0, by decide⟩ ⟨3, by decide⟩; exact absurd hb (by decide)
theorem q_21_98 : ¬ FinImplies Eq46 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_99 : ¬ FinImplies Eq46 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_100 : ¬ FinImplies Eq46 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_21_101 : ¬ FinImplies Eq46 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_102 : ¬ FinImplies Eq46 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq46 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_21_103 : ¬ FinImplies Eq46 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq46 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_0 : FinImplies Eq47 Eq0 := (((atomic_47_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_22_1 : ¬ FinImplies Eq47 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_2 : FinImplies Eq47 Eq2 := atomic_47_2.toFin
theorem q_22_3 : ¬ FinImplies Eq47 Eq3 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_4 : ¬ FinImplies Eq47 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_5 : FinImplies Eq47 Eq7 := (atomic_47_2.toFin.trans atomic_2_7.toFin)
theorem q_22_6 : ¬ FinImplies Eq47 Eq8 := by
  intro h; have hb := @h 4 model20Magma model20_isShelf model20_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_7 : ¬ FinImplies Eq47 Eq9 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_8 : ¬ FinImplies Eq47 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_9 : ¬ FinImplies Eq47 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_10 : ¬ FinImplies Eq47 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_11 : FinImplies Eq47 Eq22 := (atomic_47_2.toFin.trans atomic_2_22.toFin)
theorem q_22_12 : ¬ FinImplies Eq47 Eq24 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_13 : ¬ FinImplies Eq47 Eq25 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_14 : ¬ FinImplies Eq47 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_15 : ¬ FinImplies Eq47 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_16 : ¬ FinImplies Eq47 Eq37 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_17 : ¬ FinImplies Eq47 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_18 : ¬ FinImplies Eq47 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_19 : ¬ FinImplies Eq47 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_20 : ¬ FinImplies Eq47 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_21 : FinImplies Eq47 Eq46 := (atomic_47_2.toFin.trans atomic_2_46.toFin)
theorem q_22_22 : FinImplies Eq47 Eq47 := fun _ _ _ h => h
theorem q_22_23 : ¬ FinImplies Eq47 Eq48 := by
  intro h; have hb := @h 4 model20Magma model20_isShelf model20_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_24 : ¬ FinImplies Eq47 Eq51 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_25 : ¬ FinImplies Eq47 Eq52 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_26 : ¬ FinImplies Eq47 Eq54 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_27 : ¬ FinImplies Eq47 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_28 : ¬ FinImplies Eq47 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_29 : ¬ FinImplies Eq47 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_30 : ¬ FinImplies Eq47 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_31 : ¬ FinImplies Eq47 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_32 : ¬ FinImplies Eq47 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_33 : ¬ FinImplies Eq47 Eq100 := by
  intro h; have hb := @h 4 model20Magma model20_isShelf model20_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_34 : ¬ FinImplies Eq47 Eq101 := by
  intro h; have hb := @h 4 model20Magma model20_isShelf model20_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_35 : ¬ FinImplies Eq47 Eq103 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_36 : ¬ FinImplies Eq47 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_37 : ¬ FinImplies Eq47 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_38 : ¬ FinImplies Eq47 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_39 : ¬ FinImplies Eq47 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_40 : ¬ FinImplies Eq47 Eq158 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_41 : ¬ FinImplies Eq47 Eq160 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_42 : ¬ FinImplies Eq47 Eq161 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_43 : ¬ FinImplies Eq47 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_44 : ¬ FinImplies Eq47 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_45 : FinImplies Eq47 Eq202 := ((atomic_47_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_22_46 : ¬ FinImplies Eq47 Eq204 := by
  intro h; have hb := @h 4 model20Magma model20_isShelf model20_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_47 : ¬ FinImplies Eq47 Eq205 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_48 : ¬ FinImplies Eq47 Eq207 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_49 : ¬ FinImplies Eq47 Eq208 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_50 : ¬ FinImplies Eq47 Eq210 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_51 : ¬ FinImplies Eq47 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_52 : ¬ FinImplies Eq47 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_53 : ¬ FinImplies Eq47 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_54 : ¬ FinImplies Eq47 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_55 : ¬ FinImplies Eq47 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_56 : ¬ FinImplies Eq47 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_57 : ¬ FinImplies Eq47 Eq256 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_58 : ¬ FinImplies Eq47 Eq259 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_59 : ¬ FinImplies Eq47 Eq262 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_60 : ¬ FinImplies Eq47 Eq263 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_61 : ¬ FinImplies Eq47 Eq265 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_62 : ¬ FinImplies Eq47 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_63 : ¬ FinImplies Eq47 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_64 : ¬ FinImplies Eq47 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_65 : FinImplies Eq47 Eq306 := ((atomic_47_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_22_66 : ¬ FinImplies Eq47 Eq307 := by
  intro h; have hb := @h 4 model20Magma model20_isShelf model20_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_67 : ¬ FinImplies Eq47 Eq308 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_68 : ¬ FinImplies Eq47 Eq309 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_69 : ¬ FinImplies Eq47 Eq310 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_70 : ¬ FinImplies Eq47 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_71 : ¬ FinImplies Eq47 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_72 : ¬ FinImplies Eq47 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_73 : ¬ FinImplies Eq47 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_74 : ¬ FinImplies Eq47 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_75 : ¬ FinImplies Eq47 Eq322 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_76 : ¬ FinImplies Eq47 Eq324 := by
  intro h; have hb := @h 8 model33Magma model33_isShelf model33_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_77 : FinImplies Eq47 Eq325 := (atomic_47_2.toFin.trans atomic_2_325.toFin)
theorem q_22_78 : ¬ FinImplies Eq47 Eq326 := by
  intro h; have hb := @h 4 model20Magma model20_isShelf model20_sat_Eq47 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_79 : ¬ FinImplies Eq47 Eq328 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_80 : ¬ FinImplies Eq47 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_81 : ¬ FinImplies Eq47 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_82 : ¬ FinImplies Eq47 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_83 : ¬ FinImplies Eq47 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_84 : FinImplies Eq47 Eq358 := ((atomic_47_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_22_85 : ¬ FinImplies Eq47 Eq359 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_86 : ¬ FinImplies Eq47 Eq360 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_87 : ¬ FinImplies Eq47 Eq361 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_88 : ¬ FinImplies Eq47 Eq362 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_89 : ¬ FinImplies Eq47 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_90 : ¬ FinImplies Eq47 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_91 : ¬ FinImplies Eq47 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_92 : ¬ FinImplies Eq47 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_93 : ¬ FinImplies Eq47 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_94 : ¬ FinImplies Eq47 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_95 : ¬ FinImplies Eq47 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_96 : ¬ FinImplies Eq47 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_97 : FinImplies Eq47 Eq374 := (atomic_47_2.toFin.trans atomic_2_374.toFin)
theorem q_22_98 : ¬ FinImplies Eq47 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq47 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_22_99 : ¬ FinImplies Eq47 Eq378 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_100 : ¬ FinImplies Eq47 Eq380 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq47 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_22_101 : ¬ FinImplies Eq47 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_102 : ¬ FinImplies Eq47 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_22_103 : ¬ FinImplies Eq47 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq47 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_0 : FinImplies Eq48 Eq0 := ((atomic_48_46.toFin.trans atomic_46_358.toFin).trans atomic_358_0.toFin)
theorem q_23_1 : ¬ FinImplies Eq48 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_2 : ¬ FinImplies Eq48 Eq2 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_3 : ¬ FinImplies Eq48 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_4 : ¬ FinImplies Eq48 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_5 : ¬ FinImplies Eq48 Eq7 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_6 : ¬ FinImplies Eq48 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_7 : ¬ FinImplies Eq48 Eq9 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_8 : ¬ FinImplies Eq48 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_9 : ¬ FinImplies Eq48 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_10 : ¬ FinImplies Eq48 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_11 : ¬ FinImplies Eq48 Eq22 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_12 : ¬ FinImplies Eq48 Eq24 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_13 : ¬ FinImplies Eq48 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_14 : ¬ FinImplies Eq48 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_15 : ¬ FinImplies Eq48 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_16 : ¬ FinImplies Eq48 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_17 : ¬ FinImplies Eq48 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_18 : ¬ FinImplies Eq48 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_19 : ¬ FinImplies Eq48 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_20 : ¬ FinImplies Eq48 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_21 : FinImplies Eq48 Eq46 := atomic_48_46.toFin
theorem q_23_22 : ¬ FinImplies Eq48 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_23 : FinImplies Eq48 Eq48 := fun _ _ _ h => h
theorem q_23_24 : ¬ FinImplies Eq48 Eq51 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq48 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_23_25 : ¬ FinImplies Eq48 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_26 : ¬ FinImplies Eq48 Eq54 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq48 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_23_27 : ¬ FinImplies Eq48 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_28 : ¬ FinImplies Eq48 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_29 : ¬ FinImplies Eq48 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_30 : ¬ FinImplies Eq48 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_31 : ¬ FinImplies Eq48 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_32 : ¬ FinImplies Eq48 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_33 : ¬ FinImplies Eq48 Eq100 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_34 : ¬ FinImplies Eq48 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_35 : ¬ FinImplies Eq48 Eq103 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_36 : ¬ FinImplies Eq48 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_37 : ¬ FinImplies Eq48 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_38 : ¬ FinImplies Eq48 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_39 : ¬ FinImplies Eq48 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_40 : ¬ FinImplies Eq48 Eq158 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_41 : ¬ FinImplies Eq48 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_42 : ¬ FinImplies Eq48 Eq161 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_43 : ¬ FinImplies Eq48 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_44 : ¬ FinImplies Eq48 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_45 : ¬ FinImplies Eq48 Eq202 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_46 : ¬ FinImplies Eq48 Eq204 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_47 : ¬ FinImplies Eq48 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_48 : ¬ FinImplies Eq48 Eq207 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_49 : ¬ FinImplies Eq48 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_50 : ¬ FinImplies Eq48 Eq210 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_51 : ¬ FinImplies Eq48 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_52 : ¬ FinImplies Eq48 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_53 : ¬ FinImplies Eq48 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_54 : ¬ FinImplies Eq48 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_55 : ¬ FinImplies Eq48 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_56 : ¬ FinImplies Eq48 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_57 : ¬ FinImplies Eq48 Eq256 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_58 : ¬ FinImplies Eq48 Eq259 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_59 : ¬ FinImplies Eq48 Eq262 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_60 : ¬ FinImplies Eq48 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_61 : ¬ FinImplies Eq48 Eq265 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_62 : ¬ FinImplies Eq48 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_63 : ¬ FinImplies Eq48 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_64 : ¬ FinImplies Eq48 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_65 : ¬ FinImplies Eq48 Eq306 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_66 : ¬ FinImplies Eq48 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_67 : ¬ FinImplies Eq48 Eq308 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_68 : ¬ FinImplies Eq48 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_69 : ¬ FinImplies Eq48 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_70 : ¬ FinImplies Eq48 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_71 : ¬ FinImplies Eq48 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_72 : ¬ FinImplies Eq48 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_73 : ¬ FinImplies Eq48 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_74 : ¬ FinImplies Eq48 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_75 : ¬ FinImplies Eq48 Eq322 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_76 : ¬ FinImplies Eq48 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_77 : ¬ FinImplies Eq48 Eq325 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_78 : ¬ FinImplies Eq48 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_79 : ¬ FinImplies Eq48 Eq328 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_80 : ¬ FinImplies Eq48 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_81 : ¬ FinImplies Eq48 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_82 : ¬ FinImplies Eq48 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_83 : ¬ FinImplies Eq48 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_84 : FinImplies Eq48 Eq358 := (atomic_48_46.toFin.trans atomic_46_358.toFin)
theorem q_23_85 : ¬ FinImplies Eq48 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_86 : ¬ FinImplies Eq48 Eq360 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq48 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_23_87 : ¬ FinImplies Eq48 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_88 : ¬ FinImplies Eq48 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_89 : ¬ FinImplies Eq48 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_90 : ¬ FinImplies Eq48 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_91 : ¬ FinImplies Eq48 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_92 : ¬ FinImplies Eq48 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_93 : ¬ FinImplies Eq48 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_94 : ¬ FinImplies Eq48 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_95 : ¬ FinImplies Eq48 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_96 : ¬ FinImplies Eq48 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_97 : ¬ FinImplies Eq48 Eq374 := by
  intro h; have hb := @h 9 model35Magma model35_isShelf model35_sat_Eq48 ⟨0, by decide⟩ ⟨3, by decide⟩; exact absurd hb (by decide)
theorem q_23_98 : ¬ FinImplies Eq48 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq48 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_23_99 : ¬ FinImplies Eq48 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_100 : ¬ FinImplies Eq48 Eq380 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq48 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_23_101 : ¬ FinImplies Eq48 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_102 : ¬ FinImplies Eq48 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_23_103 : ¬ FinImplies Eq48 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq48 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_0 : FinImplies Eq51 Eq0 := ((atomic_51_360.toFin.trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_24_1 : ¬ FinImplies Eq51 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_2 : ¬ FinImplies Eq51 Eq2 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_3 : ¬ FinImplies Eq51 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_4 : ¬ FinImplies Eq51 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_5 : ¬ FinImplies Eq51 Eq7 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_6 : ¬ FinImplies Eq51 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_7 : ¬ FinImplies Eq51 Eq9 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_8 : ¬ FinImplies Eq51 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_9 : ¬ FinImplies Eq51 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_10 : ¬ FinImplies Eq51 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_11 : ¬ FinImplies Eq51 Eq22 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_12 : ¬ FinImplies Eq51 Eq24 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_13 : ¬ FinImplies Eq51 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_14 : ¬ FinImplies Eq51 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_15 : ¬ FinImplies Eq51 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_16 : ¬ FinImplies Eq51 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_17 : ¬ FinImplies Eq51 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_18 : ¬ FinImplies Eq51 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_19 : ¬ FinImplies Eq51 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_20 : ¬ FinImplies Eq51 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_21 : FinImplies Eq51 Eq46 := (atomic_51_48.toFin.trans atomic_48_46.toFin)
theorem q_24_22 : ¬ FinImplies Eq51 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_23 : FinImplies Eq51 Eq48 := atomic_51_48.toFin
theorem q_24_24 : FinImplies Eq51 Eq51 := fun _ _ _ h => h
theorem q_24_25 : ¬ FinImplies Eq51 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_26 : FinImplies Eq51 Eq54 := atomic_51_54.toFin
theorem q_24_27 : ¬ FinImplies Eq51 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_28 : ¬ FinImplies Eq51 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_29 : ¬ FinImplies Eq51 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_30 : ¬ FinImplies Eq51 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_31 : ¬ FinImplies Eq51 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_32 : ¬ FinImplies Eq51 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_33 : ¬ FinImplies Eq51 Eq100 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_34 : ¬ FinImplies Eq51 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_35 : ¬ FinImplies Eq51 Eq103 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_36 : ¬ FinImplies Eq51 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_37 : ¬ FinImplies Eq51 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_38 : ¬ FinImplies Eq51 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_39 : ¬ FinImplies Eq51 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_40 : ¬ FinImplies Eq51 Eq158 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_41 : ¬ FinImplies Eq51 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_42 : ¬ FinImplies Eq51 Eq161 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_43 : ¬ FinImplies Eq51 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_44 : ¬ FinImplies Eq51 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_45 : ¬ FinImplies Eq51 Eq202 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_46 : ¬ FinImplies Eq51 Eq204 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_47 : ¬ FinImplies Eq51 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_48 : ¬ FinImplies Eq51 Eq207 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_49 : ¬ FinImplies Eq51 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_50 : ¬ FinImplies Eq51 Eq210 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_51 : ¬ FinImplies Eq51 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_52 : ¬ FinImplies Eq51 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_53 : ¬ FinImplies Eq51 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_54 : ¬ FinImplies Eq51 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_55 : ¬ FinImplies Eq51 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_56 : ¬ FinImplies Eq51 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_57 : ¬ FinImplies Eq51 Eq256 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_58 : ¬ FinImplies Eq51 Eq259 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_59 : ¬ FinImplies Eq51 Eq262 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_60 : ¬ FinImplies Eq51 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_61 : ¬ FinImplies Eq51 Eq265 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_62 : ¬ FinImplies Eq51 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_63 : ¬ FinImplies Eq51 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_64 : ¬ FinImplies Eq51 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_65 : ¬ FinImplies Eq51 Eq306 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_66 : ¬ FinImplies Eq51 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_67 : ¬ FinImplies Eq51 Eq308 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_68 : ¬ FinImplies Eq51 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_69 : ¬ FinImplies Eq51 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_70 : ¬ FinImplies Eq51 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_71 : ¬ FinImplies Eq51 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_72 : ¬ FinImplies Eq51 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_73 : ¬ FinImplies Eq51 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_74 : ¬ FinImplies Eq51 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_75 : ¬ FinImplies Eq51 Eq322 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_76 : ¬ FinImplies Eq51 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_77 : ¬ FinImplies Eq51 Eq325 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_78 : ¬ FinImplies Eq51 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_79 : ¬ FinImplies Eq51 Eq328 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_80 : ¬ FinImplies Eq51 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_81 : ¬ FinImplies Eq51 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_82 : ¬ FinImplies Eq51 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_83 : ¬ FinImplies Eq51 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_84 : FinImplies Eq51 Eq358 := (atomic_51_360.toFin.trans atomic_360_358.toFin)
theorem q_24_85 : ¬ FinImplies Eq51 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_86 : FinImplies Eq51 Eq360 := atomic_51_360.toFin
theorem q_24_87 : ¬ FinImplies Eq51 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_88 : ¬ FinImplies Eq51 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_89 : ¬ FinImplies Eq51 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_90 : ¬ FinImplies Eq51 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_91 : ¬ FinImplies Eq51 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_92 : ¬ FinImplies Eq51 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_93 : ¬ FinImplies Eq51 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_94 : ¬ FinImplies Eq51 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_95 : ¬ FinImplies Eq51 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_96 : ¬ FinImplies Eq51 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_24_97 : FinImplies Eq51 Eq374 := (atomic_51_54.toFin.trans atomic_54_374.toFin)
theorem q_24_98 : FinImplies Eq51 Eq377 := atomic_51_377.toFin
theorem q_24_99 : ¬ FinImplies Eq51 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_100 : ¬ FinImplies Eq51 Eq380 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_24_101 : ¬ FinImplies Eq51 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_102 : ¬ FinImplies Eq51 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_24_103 : ¬ FinImplies Eq51 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq51 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_0 : FinImplies Eq52 Eq0 := (((atomic_52_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_25_1 : ¬ FinImplies Eq52 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_2 : FinImplies Eq52 Eq2 := atomic_52_2.toFin
theorem q_25_3 : ¬ FinImplies Eq52 Eq3 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_4 : ¬ FinImplies Eq52 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_5 : FinImplies Eq52 Eq7 := (atomic_52_2.toFin.trans atomic_2_7.toFin)
theorem q_25_6 : ¬ FinImplies Eq52 Eq8 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_7 : ¬ FinImplies Eq52 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_8 : ¬ FinImplies Eq52 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_9 : ¬ FinImplies Eq52 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_10 : ¬ FinImplies Eq52 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_11 : FinImplies Eq52 Eq22 := (atomic_52_2.toFin.trans atomic_2_22.toFin)
theorem q_25_12 : ¬ FinImplies Eq52 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_13 : ¬ FinImplies Eq52 Eq25 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_14 : ¬ FinImplies Eq52 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_15 : ¬ FinImplies Eq52 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_16 : ¬ FinImplies Eq52 Eq37 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_17 : ¬ FinImplies Eq52 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_18 : ¬ FinImplies Eq52 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_19 : ¬ FinImplies Eq52 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_20 : ¬ FinImplies Eq52 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_21 : FinImplies Eq52 Eq46 := (atomic_52_2.toFin.trans atomic_2_46.toFin)
theorem q_25_22 : ¬ FinImplies Eq52 Eq47 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_23 : ¬ FinImplies Eq52 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_24 : ¬ FinImplies Eq52 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_25 : FinImplies Eq52 Eq52 := fun _ _ _ h => h
theorem q_25_26 : ¬ FinImplies Eq52 Eq54 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_27 : ¬ FinImplies Eq52 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_28 : ¬ FinImplies Eq52 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_29 : ¬ FinImplies Eq52 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_30 : ¬ FinImplies Eq52 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_31 : ¬ FinImplies Eq52 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_32 : ¬ FinImplies Eq52 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_33 : ¬ FinImplies Eq52 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_34 : ¬ FinImplies Eq52 Eq101 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_35 : ¬ FinImplies Eq52 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_36 : ¬ FinImplies Eq52 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_37 : ¬ FinImplies Eq52 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_38 : ¬ FinImplies Eq52 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_39 : ¬ FinImplies Eq52 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_40 : ¬ FinImplies Eq52 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_41 : ¬ FinImplies Eq52 Eq160 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_42 : ¬ FinImplies Eq52 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_43 : ¬ FinImplies Eq52 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_44 : ¬ FinImplies Eq52 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_45 : FinImplies Eq52 Eq202 := ((atomic_52_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_25_46 : ¬ FinImplies Eq52 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_47 : ¬ FinImplies Eq52 Eq205 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_48 : ¬ FinImplies Eq52 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_49 : ¬ FinImplies Eq52 Eq208 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_50 : ¬ FinImplies Eq52 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_51 : ¬ FinImplies Eq52 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_52 : ¬ FinImplies Eq52 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_53 : ¬ FinImplies Eq52 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_54 : ¬ FinImplies Eq52 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_55 : ¬ FinImplies Eq52 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_56 : ¬ FinImplies Eq52 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_57 : ¬ FinImplies Eq52 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_58 : ¬ FinImplies Eq52 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_59 : ¬ FinImplies Eq52 Eq262 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_60 : ¬ FinImplies Eq52 Eq263 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_61 : ¬ FinImplies Eq52 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_62 : ¬ FinImplies Eq52 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_63 : ¬ FinImplies Eq52 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_64 : ¬ FinImplies Eq52 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_65 : FinImplies Eq52 Eq306 := ((atomic_52_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_25_66 : ¬ FinImplies Eq52 Eq307 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_67 : ¬ FinImplies Eq52 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_68 : ¬ FinImplies Eq52 Eq309 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_69 : ¬ FinImplies Eq52 Eq310 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_70 : ¬ FinImplies Eq52 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_71 : ¬ FinImplies Eq52 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_72 : ¬ FinImplies Eq52 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_73 : ¬ FinImplies Eq52 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_74 : ¬ FinImplies Eq52 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_75 : ¬ FinImplies Eq52 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_76 : ¬ FinImplies Eq52 Eq324 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_77 : FinImplies Eq52 Eq325 := (atomic_52_2.toFin.trans atomic_2_325.toFin)
theorem q_25_78 : ¬ FinImplies Eq52 Eq326 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_79 : ¬ FinImplies Eq52 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_80 : ¬ FinImplies Eq52 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_81 : ¬ FinImplies Eq52 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_82 : ¬ FinImplies Eq52 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_83 : ¬ FinImplies Eq52 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_84 : FinImplies Eq52 Eq358 := ((atomic_52_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_25_85 : ¬ FinImplies Eq52 Eq359 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_86 : ¬ FinImplies Eq52 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_87 : ¬ FinImplies Eq52 Eq361 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_88 : ¬ FinImplies Eq52 Eq362 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_89 : ¬ FinImplies Eq52 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_90 : ¬ FinImplies Eq52 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_91 : ¬ FinImplies Eq52 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_92 : ¬ FinImplies Eq52 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_93 : ¬ FinImplies Eq52 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_94 : ¬ FinImplies Eq52 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_95 : ¬ FinImplies Eq52 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_96 : ¬ FinImplies Eq52 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_25_97 : FinImplies Eq52 Eq374 := (atomic_52_2.toFin.trans atomic_2_374.toFin)
theorem q_25_98 : ¬ FinImplies Eq52 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_99 : ¬ FinImplies Eq52 Eq378 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_100 : ¬ FinImplies Eq52 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_101 : ¬ FinImplies Eq52 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_102 : ¬ FinImplies Eq52 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_25_103 : ¬ FinImplies Eq52 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq52 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_0 : FinImplies Eq54 Eq0 := ((atomic_54_46.toFin.trans atomic_46_358.toFin).trans atomic_358_0.toFin)
theorem q_26_1 : ¬ FinImplies Eq54 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_2 : ¬ FinImplies Eq54 Eq2 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq54 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_3 : ¬ FinImplies Eq54 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_4 : ¬ FinImplies Eq54 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_5 : ¬ FinImplies Eq54 Eq7 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq54 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_6 : ¬ FinImplies Eq54 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_7 : ¬ FinImplies Eq54 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_8 : ¬ FinImplies Eq54 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_9 : ¬ FinImplies Eq54 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_10 : ¬ FinImplies Eq54 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_11 : ¬ FinImplies Eq54 Eq22 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq54 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_12 : ¬ FinImplies Eq54 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_13 : ¬ FinImplies Eq54 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_14 : ¬ FinImplies Eq54 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_15 : ¬ FinImplies Eq54 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_16 : ¬ FinImplies Eq54 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_17 : ¬ FinImplies Eq54 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_18 : ¬ FinImplies Eq54 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_19 : ¬ FinImplies Eq54 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_20 : ¬ FinImplies Eq54 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_21 : FinImplies Eq54 Eq46 := atomic_54_46.toFin
theorem q_26_22 : ¬ FinImplies Eq54 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_23 : ¬ FinImplies Eq54 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_24 : ¬ FinImplies Eq54 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_25 : ¬ FinImplies Eq54 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_26 : FinImplies Eq54 Eq54 := fun _ _ _ h => h
theorem q_26_27 : ¬ FinImplies Eq54 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_28 : ¬ FinImplies Eq54 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_29 : ¬ FinImplies Eq54 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_30 : ¬ FinImplies Eq54 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_31 : ¬ FinImplies Eq54 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_32 : ¬ FinImplies Eq54 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_33 : ¬ FinImplies Eq54 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_34 : ¬ FinImplies Eq54 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_35 : ¬ FinImplies Eq54 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_36 : ¬ FinImplies Eq54 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_37 : ¬ FinImplies Eq54 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_38 : ¬ FinImplies Eq54 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_39 : ¬ FinImplies Eq54 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_40 : ¬ FinImplies Eq54 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_41 : ¬ FinImplies Eq54 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_42 : ¬ FinImplies Eq54 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_43 : ¬ FinImplies Eq54 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_44 : ¬ FinImplies Eq54 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_45 : ¬ FinImplies Eq54 Eq202 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq54 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_46 : ¬ FinImplies Eq54 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_47 : ¬ FinImplies Eq54 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_48 : ¬ FinImplies Eq54 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_49 : ¬ FinImplies Eq54 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_50 : ¬ FinImplies Eq54 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_51 : ¬ FinImplies Eq54 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_52 : ¬ FinImplies Eq54 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_53 : ¬ FinImplies Eq54 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_54 : ¬ FinImplies Eq54 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_55 : ¬ FinImplies Eq54 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_56 : ¬ FinImplies Eq54 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_57 : ¬ FinImplies Eq54 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_58 : ¬ FinImplies Eq54 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_59 : ¬ FinImplies Eq54 Eq262 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_60 : ¬ FinImplies Eq54 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_61 : ¬ FinImplies Eq54 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_62 : ¬ FinImplies Eq54 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_63 : ¬ FinImplies Eq54 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_64 : ¬ FinImplies Eq54 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_65 : ¬ FinImplies Eq54 Eq306 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq54 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_66 : ¬ FinImplies Eq54 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_67 : ¬ FinImplies Eq54 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_68 : ¬ FinImplies Eq54 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_69 : ¬ FinImplies Eq54 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_70 : ¬ FinImplies Eq54 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_71 : ¬ FinImplies Eq54 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_72 : ¬ FinImplies Eq54 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_73 : ¬ FinImplies Eq54 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_74 : ¬ FinImplies Eq54 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_75 : ¬ FinImplies Eq54 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_76 : ¬ FinImplies Eq54 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_77 : ¬ FinImplies Eq54 Eq325 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_78 : ¬ FinImplies Eq54 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_79 : ¬ FinImplies Eq54 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_80 : ¬ FinImplies Eq54 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_81 : ¬ FinImplies Eq54 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_82 : ¬ FinImplies Eq54 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_83 : ¬ FinImplies Eq54 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_84 : FinImplies Eq54 Eq358 := (atomic_54_46.toFin.trans atomic_46_358.toFin)
theorem q_26_85 : ¬ FinImplies Eq54 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_86 : ¬ FinImplies Eq54 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_87 : ¬ FinImplies Eq54 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_88 : ¬ FinImplies Eq54 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_89 : ¬ FinImplies Eq54 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_90 : ¬ FinImplies Eq54 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_91 : ¬ FinImplies Eq54 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_92 : ¬ FinImplies Eq54 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_93 : ¬ FinImplies Eq54 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_94 : ¬ FinImplies Eq54 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_95 : ¬ FinImplies Eq54 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_96 : ¬ FinImplies Eq54 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_26_97 : FinImplies Eq54 Eq374 := atomic_54_374.toFin
theorem q_26_98 : ¬ FinImplies Eq54 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_99 : ¬ FinImplies Eq54 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_100 : ¬ FinImplies Eq54 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_101 : ¬ FinImplies Eq54 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_102 : ¬ FinImplies Eq54 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_26_103 : ¬ FinImplies Eq54 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq54 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_0 : FinImplies Eq61 Eq0 := (((atomic_61_51.toFin.trans atomic_51_360.toFin).trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_27_1 : ¬ FinImplies Eq61 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_2 : ¬ FinImplies Eq61 Eq2 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_3 : ¬ FinImplies Eq61 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_4 : ¬ FinImplies Eq61 Eq4 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_5 : ¬ FinImplies Eq61 Eq7 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_6 : ¬ FinImplies Eq61 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_7 : ¬ FinImplies Eq61 Eq9 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_8 : ¬ FinImplies Eq61 Eq12 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_9 : ¬ FinImplies Eq61 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_10 : ¬ FinImplies Eq61 Eq15 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_11 : ¬ FinImplies Eq61 Eq22 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_12 : ¬ FinImplies Eq61 Eq24 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_13 : ¬ FinImplies Eq61 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_14 : ¬ FinImplies Eq61 Eq27 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_15 : ¬ FinImplies Eq61 Eq30 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_16 : ¬ FinImplies Eq61 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_17 : FinImplies Eq61 Eq38 := atomic_61_38.toFin
theorem q_27_18 : ¬ FinImplies Eq61 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_19 : ¬ FinImplies Eq61 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_20 : ¬ FinImplies Eq61 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_21 : FinImplies Eq61 Eq46 := (atomic_61_64.toFin.trans atomic_64_46.toFin)
theorem q_27_22 : ¬ FinImplies Eq61 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_23 : FinImplies Eq61 Eq48 := (atomic_61_51.toFin.trans atomic_51_48.toFin)
theorem q_27_24 : FinImplies Eq61 Eq51 := atomic_61_51.toFin
theorem q_27_25 : ¬ FinImplies Eq61 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_26 : FinImplies Eq61 Eq54 := (atomic_61_51.toFin.trans atomic_51_54.toFin)
theorem q_27_27 : FinImplies Eq61 Eq61 := fun _ _ _ h => h
theorem q_27_28 : ¬ FinImplies Eq61 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_29 : FinImplies Eq61 Eq64 := atomic_61_64.toFin
theorem q_27_30 : FinImplies Eq61 Eq71 := atomic_61_71.toFin
theorem q_27_31 : ¬ FinImplies Eq61 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_32 : FinImplies Eq61 Eq74 := atomic_61_74.toFin
theorem q_27_33 : ¬ FinImplies Eq61 Eq100 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_34 : ¬ FinImplies Eq61 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_35 : ¬ FinImplies Eq61 Eq103 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_36 : ¬ FinImplies Eq61 Eq116 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_37 : ¬ FinImplies Eq61 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_38 : ¬ FinImplies Eq61 Eq123 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_39 : ¬ FinImplies Eq61 Eq137 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_40 : ¬ FinImplies Eq61 Eq158 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_41 : ¬ FinImplies Eq61 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_42 : ¬ FinImplies Eq61 Eq161 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_43 : ¬ FinImplies Eq61 Eq165 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_44 : ¬ FinImplies Eq61 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_45 : ¬ FinImplies Eq61 Eq202 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_46 : ¬ FinImplies Eq61 Eq204 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_47 : ¬ FinImplies Eq61 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_48 : ¬ FinImplies Eq61 Eq207 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_49 : ¬ FinImplies Eq61 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_50 : ¬ FinImplies Eq61 Eq210 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_51 : ¬ FinImplies Eq61 Eq217 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_52 : ¬ FinImplies Eq61 Eq220 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_53 : ¬ FinImplies Eq61 Eq223 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_54 : ¬ FinImplies Eq61 Eq227 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_55 : ¬ FinImplies Eq61 Eq230 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_56 : ¬ FinImplies Eq61 Eq237 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_57 : ¬ FinImplies Eq61 Eq256 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_58 : ¬ FinImplies Eq61 Eq259 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_59 : ¬ FinImplies Eq61 Eq262 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_60 : ¬ FinImplies Eq61 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_61 : ¬ FinImplies Eq61 Eq265 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_62 : ¬ FinImplies Eq61 Eq269 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_63 : ¬ FinImplies Eq61 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_64 : ¬ FinImplies Eq61 Eq272 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_65 : ¬ FinImplies Eq61 Eq306 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_66 : ¬ FinImplies Eq61 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_67 : ¬ FinImplies Eq61 Eq308 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_68 : ¬ FinImplies Eq61 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_69 : ¬ FinImplies Eq61 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_70 : ¬ FinImplies Eq61 Eq311 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_71 : ¬ FinImplies Eq61 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_72 : ¬ FinImplies Eq61 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_73 : ¬ FinImplies Eq61 Eq314 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_74 : ¬ FinImplies Eq61 Eq317 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_75 : ¬ FinImplies Eq61 Eq322 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_76 : ¬ FinImplies Eq61 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_77 : ¬ FinImplies Eq61 Eq325 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_78 : ¬ FinImplies Eq61 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_79 : ¬ FinImplies Eq61 Eq328 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_80 : ¬ FinImplies Eq61 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_81 : ¬ FinImplies Eq61 Eq332 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_82 : ¬ FinImplies Eq61 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_83 : ¬ FinImplies Eq61 Eq335 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_84 : FinImplies Eq61 Eq358 := ((atomic_61_51.toFin.trans atomic_51_360.toFin).trans atomic_360_358.toFin)
theorem q_27_85 : ¬ FinImplies Eq61 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_86 : FinImplies Eq61 Eq360 := (atomic_61_51.toFin.trans atomic_51_360.toFin)
theorem q_27_87 : ¬ FinImplies Eq61 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_88 : ¬ FinImplies Eq61 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_89 : FinImplies Eq61 Eq363 := ((atomic_61_38.toFin.trans atomic_38_369.toFin).trans atomic_369_363.toFin)
theorem q_27_90 : ¬ FinImplies Eq61 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_91 : ¬ FinImplies Eq61 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_92 : FinImplies Eq61 Eq366 := ((atomic_61_38.toFin.trans atomic_38_369.toFin).trans atomic_369_366.toFin)
theorem q_27_93 : ¬ FinImplies Eq61 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_94 : FinImplies Eq61 Eq369 := (atomic_61_38.toFin.trans atomic_38_369.toFin)
theorem q_27_95 : ¬ FinImplies Eq61 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_27_96 : ¬ FinImplies Eq61 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_97 : FinImplies Eq61 Eq374 := (atomic_61_64.toFin.trans atomic_64_374.toFin)
theorem q_27_98 : FinImplies Eq61 Eq377 := (atomic_61_51.toFin.trans atomic_51_377.toFin)
theorem q_27_99 : ¬ FinImplies Eq61 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_100 : FinImplies Eq61 Eq380 := (atomic_61_38.toFin.trans atomic_38_380.toFin)
theorem q_27_101 : ¬ FinImplies Eq61 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq61 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_27_102 : FinImplies Eq61 Eq384 := ((atomic_61_38.toFin.trans atomic_38_394.toFin).trans atomic_394_384.toFin)
theorem q_27_103 : FinImplies Eq61 Eq394 := (atomic_61_38.toFin.trans atomic_38_394.toFin)

def qRowBool_21 (cj : Fin 104) : Bool :=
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

def qRowBool_22 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_23 (cj : Fin 104) : Bool :=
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
                true
          else
            if cj.val < 24 then
              if cj.val < 23 then
                false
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

def qRowBool_24 (cj : Fin 104) : Bool :=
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
                true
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
                true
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

def qRowBool_25 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_26 (cj : Fin 104) : Bool :=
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

def qRowBool_27 (cj : Fin 104) : Bool :=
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

end

end SelfDistributive.QuotientMatrix
