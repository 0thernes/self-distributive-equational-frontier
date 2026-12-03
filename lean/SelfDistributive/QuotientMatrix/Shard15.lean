module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 15 (classes 98..103, 624 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_98_0 : FinImplies Eq377 Eq0 := (atomic_377_358.toFin.trans atomic_358_0.toFin)
theorem q_98_1 : ¬ FinImplies Eq377 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_2 : ¬ FinImplies Eq377 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_3 : ¬ FinImplies Eq377 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_4 : ¬ FinImplies Eq377 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_5 : ¬ FinImplies Eq377 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_6 : ¬ FinImplies Eq377 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_7 : ¬ FinImplies Eq377 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_8 : ¬ FinImplies Eq377 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_9 : ¬ FinImplies Eq377 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_10 : ¬ FinImplies Eq377 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_11 : ¬ FinImplies Eq377 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_12 : ¬ FinImplies Eq377 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_13 : ¬ FinImplies Eq377 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_14 : ¬ FinImplies Eq377 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_15 : ¬ FinImplies Eq377 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_16 : ¬ FinImplies Eq377 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_17 : ¬ FinImplies Eq377 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_18 : ¬ FinImplies Eq377 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_19 : ¬ FinImplies Eq377 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_20 : ¬ FinImplies Eq377 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_21 : ¬ FinImplies Eq377 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_22 : ¬ FinImplies Eq377 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_23 : ¬ FinImplies Eq377 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_24 : ¬ FinImplies Eq377 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_25 : ¬ FinImplies Eq377 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_26 : ¬ FinImplies Eq377 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_27 : ¬ FinImplies Eq377 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_28 : ¬ FinImplies Eq377 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_29 : ¬ FinImplies Eq377 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_30 : ¬ FinImplies Eq377 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_31 : ¬ FinImplies Eq377 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_32 : ¬ FinImplies Eq377 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_33 : ¬ FinImplies Eq377 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_34 : ¬ FinImplies Eq377 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_35 : ¬ FinImplies Eq377 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_36 : ¬ FinImplies Eq377 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_37 : ¬ FinImplies Eq377 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_38 : ¬ FinImplies Eq377 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_39 : ¬ FinImplies Eq377 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_40 : ¬ FinImplies Eq377 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_41 : ¬ FinImplies Eq377 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_42 : ¬ FinImplies Eq377 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_43 : ¬ FinImplies Eq377 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_44 : ¬ FinImplies Eq377 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_45 : ¬ FinImplies Eq377 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_46 : ¬ FinImplies Eq377 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_47 : ¬ FinImplies Eq377 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_48 : ¬ FinImplies Eq377 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_49 : ¬ FinImplies Eq377 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_50 : ¬ FinImplies Eq377 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_51 : ¬ FinImplies Eq377 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_52 : ¬ FinImplies Eq377 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_53 : ¬ FinImplies Eq377 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_54 : ¬ FinImplies Eq377 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_55 : ¬ FinImplies Eq377 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_56 : ¬ FinImplies Eq377 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_57 : ¬ FinImplies Eq377 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_58 : ¬ FinImplies Eq377 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_59 : ¬ FinImplies Eq377 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_60 : ¬ FinImplies Eq377 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_61 : ¬ FinImplies Eq377 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_62 : ¬ FinImplies Eq377 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_63 : ¬ FinImplies Eq377 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_64 : ¬ FinImplies Eq377 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_65 : ¬ FinImplies Eq377 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq377 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_66 : ¬ FinImplies Eq377 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_67 : ¬ FinImplies Eq377 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_68 : ¬ FinImplies Eq377 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_69 : ¬ FinImplies Eq377 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_70 : ¬ FinImplies Eq377 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_71 : ¬ FinImplies Eq377 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_72 : ¬ FinImplies Eq377 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_73 : ¬ FinImplies Eq377 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_74 : ¬ FinImplies Eq377 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_75 : ¬ FinImplies Eq377 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq377 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_76 : ¬ FinImplies Eq377 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_77 : ¬ FinImplies Eq377 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq377 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_78 : ¬ FinImplies Eq377 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_79 : ¬ FinImplies Eq377 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_80 : ¬ FinImplies Eq377 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_81 : ¬ FinImplies Eq377 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_82 : ¬ FinImplies Eq377 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_83 : ¬ FinImplies Eq377 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_84 : FinImplies Eq377 Eq358 := atomic_377_358.toFin
theorem q_98_85 : ¬ FinImplies Eq377 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_86 : ¬ FinImplies Eq377 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_87 : ¬ FinImplies Eq377 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_88 : ¬ FinImplies Eq377 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_89 : ¬ FinImplies Eq377 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_90 : ¬ FinImplies Eq377 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_91 : ¬ FinImplies Eq377 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_92 : ¬ FinImplies Eq377 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_93 : ¬ FinImplies Eq377 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_94 : ¬ FinImplies Eq377 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_95 : ¬ FinImplies Eq377 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_96 : ¬ FinImplies Eq377 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_97 : ¬ FinImplies Eq377 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq377 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_98 : FinImplies Eq377 Eq377 := fun _ _ _ h => h
theorem q_98_99 : ¬ FinImplies Eq377 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_100 : ¬ FinImplies Eq377 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_98_101 : ¬ FinImplies Eq377 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_102 : ¬ FinImplies Eq377 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq377 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_98_103 : ¬ FinImplies Eq377 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq377 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_0 : FinImplies Eq378 Eq0 := ((atomic_378_359.toFin.trans atomic_359_358.toFin).trans atomic_358_0.toFin)
theorem q_99_1 : ¬ FinImplies Eq378 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_2 : ¬ FinImplies Eq378 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_3 : ¬ FinImplies Eq378 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_4 : ¬ FinImplies Eq378 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_5 : ¬ FinImplies Eq378 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_6 : ¬ FinImplies Eq378 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_7 : ¬ FinImplies Eq378 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_8 : ¬ FinImplies Eq378 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_9 : ¬ FinImplies Eq378 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_10 : ¬ FinImplies Eq378 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_11 : ¬ FinImplies Eq378 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_12 : ¬ FinImplies Eq378 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_13 : ¬ FinImplies Eq378 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_14 : ¬ FinImplies Eq378 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_15 : ¬ FinImplies Eq378 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_16 : ¬ FinImplies Eq378 Eq37 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_17 : ¬ FinImplies Eq378 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_18 : ¬ FinImplies Eq378 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_19 : ¬ FinImplies Eq378 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_20 : ¬ FinImplies Eq378 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_21 : ¬ FinImplies Eq378 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_22 : ¬ FinImplies Eq378 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_23 : ¬ FinImplies Eq378 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_24 : ¬ FinImplies Eq378 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_25 : ¬ FinImplies Eq378 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_26 : ¬ FinImplies Eq378 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_27 : ¬ FinImplies Eq378 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_28 : ¬ FinImplies Eq378 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_29 : ¬ FinImplies Eq378 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_30 : ¬ FinImplies Eq378 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_31 : ¬ FinImplies Eq378 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_32 : ¬ FinImplies Eq378 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_33 : ¬ FinImplies Eq378 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_34 : ¬ FinImplies Eq378 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_35 : ¬ FinImplies Eq378 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_36 : ¬ FinImplies Eq378 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_37 : ¬ FinImplies Eq378 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_38 : ¬ FinImplies Eq378 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_39 : ¬ FinImplies Eq378 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_40 : ¬ FinImplies Eq378 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_41 : ¬ FinImplies Eq378 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_42 : ¬ FinImplies Eq378 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_43 : ¬ FinImplies Eq378 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_44 : ¬ FinImplies Eq378 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_45 : ¬ FinImplies Eq378 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_46 : ¬ FinImplies Eq378 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_47 : ¬ FinImplies Eq378 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_48 : ¬ FinImplies Eq378 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_49 : ¬ FinImplies Eq378 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_50 : ¬ FinImplies Eq378 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_51 : ¬ FinImplies Eq378 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_52 : ¬ FinImplies Eq378 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_53 : ¬ FinImplies Eq378 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_54 : ¬ FinImplies Eq378 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_55 : ¬ FinImplies Eq378 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_56 : ¬ FinImplies Eq378 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_57 : ¬ FinImplies Eq378 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_58 : ¬ FinImplies Eq378 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_59 : ¬ FinImplies Eq378 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_60 : ¬ FinImplies Eq378 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_61 : ¬ FinImplies Eq378 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_62 : ¬ FinImplies Eq378 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_63 : ¬ FinImplies Eq378 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_64 : ¬ FinImplies Eq378 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq378 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_65 : FinImplies Eq378 Eq306 := ((atomic_378_326.toFin.trans atomic_326_307.toFin).trans atomic_307_306.toFin)
theorem q_99_66 : FinImplies Eq378 Eq307 := (atomic_378_326.toFin.trans atomic_326_307.toFin)
theorem q_99_67 : ¬ FinImplies Eq378 Eq308 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_68 : ¬ FinImplies Eq378 Eq309 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_69 : ¬ FinImplies Eq378 Eq310 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_70 : ¬ FinImplies Eq378 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_71 : ¬ FinImplies Eq378 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_72 : ¬ FinImplies Eq378 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_73 : ¬ FinImplies Eq378 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_74 : ¬ FinImplies Eq378 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_75 : ¬ FinImplies Eq378 Eq322 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_76 : FinImplies Eq378 Eq324 := (atomic_378_326.toFin.trans atomic_326_324.toFin)
theorem q_99_77 : FinImplies Eq378 Eq325 := ((atomic_378_326.toFin.trans atomic_326_324.toFin).trans atomic_324_325.toFin)
theorem q_99_78 : FinImplies Eq378 Eq326 := atomic_378_326.toFin
theorem q_99_79 : ¬ FinImplies Eq378 Eq328 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_80 : ¬ FinImplies Eq378 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_81 : ¬ FinImplies Eq378 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_82 : ¬ FinImplies Eq378 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_83 : ¬ FinImplies Eq378 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_84 : FinImplies Eq378 Eq358 := (atomic_378_359.toFin.trans atomic_359_358.toFin)
theorem q_99_85 : FinImplies Eq378 Eq359 := atomic_378_359.toFin
theorem q_99_86 : ¬ FinImplies Eq378 Eq360 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_87 : ¬ FinImplies Eq378 Eq361 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_88 : ¬ FinImplies Eq378 Eq362 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_89 : ¬ FinImplies Eq378 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_90 : ¬ FinImplies Eq378 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_91 : ¬ FinImplies Eq378 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_92 : ¬ FinImplies Eq378 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_93 : ¬ FinImplies Eq378 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_94 : ¬ FinImplies Eq378 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_95 : ¬ FinImplies Eq378 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_96 : ¬ FinImplies Eq378 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_99_97 : ¬ FinImplies Eq378 Eq374 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_98 : FinImplies Eq378 Eq377 := atomic_378_377.toFin
theorem q_99_99 : FinImplies Eq378 Eq378 := fun _ _ _ h => h
theorem q_99_100 : ¬ FinImplies Eq378 Eq380 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq378 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_101 : ¬ FinImplies Eq378 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_102 : ¬ FinImplies Eq378 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_99_103 : ¬ FinImplies Eq378 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq378 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_0 : FinImplies Eq380 Eq0 := ((atomic_380_360.toFin.trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_100_1 : ¬ FinImplies Eq380 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_2 : ¬ FinImplies Eq380 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_3 : ¬ FinImplies Eq380 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_4 : ¬ FinImplies Eq380 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_5 : ¬ FinImplies Eq380 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_6 : ¬ FinImplies Eq380 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_7 : ¬ FinImplies Eq380 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_8 : ¬ FinImplies Eq380 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_9 : ¬ FinImplies Eq380 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_10 : ¬ FinImplies Eq380 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_11 : ¬ FinImplies Eq380 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_12 : ¬ FinImplies Eq380 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_13 : ¬ FinImplies Eq380 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_14 : ¬ FinImplies Eq380 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_15 : ¬ FinImplies Eq380 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_16 : ¬ FinImplies Eq380 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_17 : ¬ FinImplies Eq380 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_18 : ¬ FinImplies Eq380 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_19 : ¬ FinImplies Eq380 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_20 : ¬ FinImplies Eq380 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_21 : ¬ FinImplies Eq380 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_22 : ¬ FinImplies Eq380 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_23 : ¬ FinImplies Eq380 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_24 : ¬ FinImplies Eq380 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_25 : ¬ FinImplies Eq380 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_26 : ¬ FinImplies Eq380 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_27 : ¬ FinImplies Eq380 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_28 : ¬ FinImplies Eq380 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_29 : ¬ FinImplies Eq380 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_30 : ¬ FinImplies Eq380 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_31 : ¬ FinImplies Eq380 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_32 : ¬ FinImplies Eq380 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_33 : ¬ FinImplies Eq380 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_34 : ¬ FinImplies Eq380 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_35 : ¬ FinImplies Eq380 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_36 : ¬ FinImplies Eq380 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_37 : ¬ FinImplies Eq380 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_38 : ¬ FinImplies Eq380 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_39 : ¬ FinImplies Eq380 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_40 : ¬ FinImplies Eq380 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_41 : ¬ FinImplies Eq380 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_42 : ¬ FinImplies Eq380 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_43 : ¬ FinImplies Eq380 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_44 : ¬ FinImplies Eq380 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_45 : ¬ FinImplies Eq380 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_46 : ¬ FinImplies Eq380 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_47 : ¬ FinImplies Eq380 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_48 : ¬ FinImplies Eq380 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_49 : ¬ FinImplies Eq380 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_50 : ¬ FinImplies Eq380 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_51 : ¬ FinImplies Eq380 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_52 : ¬ FinImplies Eq380 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_53 : ¬ FinImplies Eq380 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_54 : ¬ FinImplies Eq380 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_55 : ¬ FinImplies Eq380 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_56 : ¬ FinImplies Eq380 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_57 : ¬ FinImplies Eq380 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_58 : ¬ FinImplies Eq380 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_59 : ¬ FinImplies Eq380 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_60 : ¬ FinImplies Eq380 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_61 : ¬ FinImplies Eq380 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_62 : ¬ FinImplies Eq380 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_63 : ¬ FinImplies Eq380 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_64 : ¬ FinImplies Eq380 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq380 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_65 : ¬ FinImplies Eq380 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq380 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_66 : ¬ FinImplies Eq380 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_67 : ¬ FinImplies Eq380 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_68 : ¬ FinImplies Eq380 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_69 : ¬ FinImplies Eq380 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_70 : ¬ FinImplies Eq380 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_71 : ¬ FinImplies Eq380 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_72 : ¬ FinImplies Eq380 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_73 : ¬ FinImplies Eq380 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_74 : ¬ FinImplies Eq380 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_75 : ¬ FinImplies Eq380 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_76 : ¬ FinImplies Eq380 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_77 : ¬ FinImplies Eq380 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_78 : ¬ FinImplies Eq380 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_79 : ¬ FinImplies Eq380 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_80 : ¬ FinImplies Eq380 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_81 : ¬ FinImplies Eq380 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_82 : ¬ FinImplies Eq380 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_83 : ¬ FinImplies Eq380 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_84 : FinImplies Eq380 Eq358 := (atomic_380_360.toFin.trans atomic_360_358.toFin)
theorem q_100_85 : ¬ FinImplies Eq380 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_86 : FinImplies Eq380 Eq360 := atomic_380_360.toFin
theorem q_100_87 : ¬ FinImplies Eq380 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_88 : ¬ FinImplies Eq380 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_89 : ¬ FinImplies Eq380 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_90 : ¬ FinImplies Eq380 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_91 : ¬ FinImplies Eq380 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_92 : ¬ FinImplies Eq380 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_93 : ¬ FinImplies Eq380 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_94 : ¬ FinImplies Eq380 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_95 : ¬ FinImplies Eq380 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_96 : ¬ FinImplies Eq380 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_100_97 : FinImplies Eq380 Eq374 := atomic_380_374.toFin
theorem q_100_98 : FinImplies Eq380 Eq377 := atomic_380_377.toFin
theorem q_100_99 : ¬ FinImplies Eq380 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_100 : FinImplies Eq380 Eq380 := fun _ _ _ h => h
theorem q_100_101 : ¬ FinImplies Eq380 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_102 : ¬ FinImplies Eq380 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_100_103 : ¬ FinImplies Eq380 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq380 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_0 : FinImplies Eq383 Eq0 := ((atomic_383_325.toFin.trans atomic_325_306.toFin).trans atomic_306_0.toFin)
theorem q_101_1 : ¬ FinImplies Eq383 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_2 : ¬ FinImplies Eq383 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_3 : ¬ FinImplies Eq383 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_4 : ¬ FinImplies Eq383 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_5 : ¬ FinImplies Eq383 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_6 : ¬ FinImplies Eq383 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_7 : ¬ FinImplies Eq383 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_8 : ¬ FinImplies Eq383 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_9 : ¬ FinImplies Eq383 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_10 : ¬ FinImplies Eq383 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_11 : ¬ FinImplies Eq383 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_12 : ¬ FinImplies Eq383 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_13 : ¬ FinImplies Eq383 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_14 : ¬ FinImplies Eq383 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_15 : ¬ FinImplies Eq383 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_16 : ¬ FinImplies Eq383 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_17 : ¬ FinImplies Eq383 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_18 : ¬ FinImplies Eq383 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_19 : ¬ FinImplies Eq383 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_20 : ¬ FinImplies Eq383 Eq42 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_21 : ¬ FinImplies Eq383 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_22 : ¬ FinImplies Eq383 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_23 : ¬ FinImplies Eq383 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_24 : ¬ FinImplies Eq383 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_25 : ¬ FinImplies Eq383 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_26 : ¬ FinImplies Eq383 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_27 : ¬ FinImplies Eq383 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_28 : ¬ FinImplies Eq383 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_29 : ¬ FinImplies Eq383 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_30 : ¬ FinImplies Eq383 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_31 : ¬ FinImplies Eq383 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_32 : ¬ FinImplies Eq383 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_33 : ¬ FinImplies Eq383 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_34 : ¬ FinImplies Eq383 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_35 : ¬ FinImplies Eq383 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_36 : ¬ FinImplies Eq383 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_37 : ¬ FinImplies Eq383 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_38 : ¬ FinImplies Eq383 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_39 : ¬ FinImplies Eq383 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_40 : ¬ FinImplies Eq383 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_41 : ¬ FinImplies Eq383 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_42 : ¬ FinImplies Eq383 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_43 : ¬ FinImplies Eq383 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_44 : ¬ FinImplies Eq383 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_45 : ¬ FinImplies Eq383 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_46 : ¬ FinImplies Eq383 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_47 : ¬ FinImplies Eq383 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_48 : ¬ FinImplies Eq383 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_49 : ¬ FinImplies Eq383 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_50 : ¬ FinImplies Eq383 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_51 : ¬ FinImplies Eq383 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_52 : ¬ FinImplies Eq383 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_53 : ¬ FinImplies Eq383 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_54 : ¬ FinImplies Eq383 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_55 : ¬ FinImplies Eq383 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_56 : ¬ FinImplies Eq383 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_57 : ¬ FinImplies Eq383 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_58 : ¬ FinImplies Eq383 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_59 : ¬ FinImplies Eq383 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_60 : ¬ FinImplies Eq383 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_61 : ¬ FinImplies Eq383 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_62 : ¬ FinImplies Eq383 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_63 : ¬ FinImplies Eq383 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_64 : ¬ FinImplies Eq383 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_65 : FinImplies Eq383 Eq306 := (atomic_383_325.toFin.trans atomic_325_306.toFin)
theorem q_101_66 : ¬ FinImplies Eq383 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_67 : ¬ FinImplies Eq383 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_68 : ¬ FinImplies Eq383 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_69 : ¬ FinImplies Eq383 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_70 : ¬ FinImplies Eq383 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_71 : ¬ FinImplies Eq383 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_72 : ¬ FinImplies Eq383 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_73 : ¬ FinImplies Eq383 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_74 : ¬ FinImplies Eq383 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_75 : ¬ FinImplies Eq383 Eq322 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_76 : ¬ FinImplies Eq383 Eq324 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_77 : FinImplies Eq383 Eq325 := atomic_383_325.toFin
theorem q_101_78 : ¬ FinImplies Eq383 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_79 : ¬ FinImplies Eq383 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_80 : ¬ FinImplies Eq383 Eq331 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_81 : ¬ FinImplies Eq383 Eq332 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_82 : ¬ FinImplies Eq383 Eq334 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_83 : ¬ FinImplies Eq383 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_84 : FinImplies Eq383 Eq358 := (atomic_383_325.toFin.trans atomic_325_358.toFin)
theorem q_101_85 : ¬ FinImplies Eq383 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_86 : ¬ FinImplies Eq383 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_87 : ¬ FinImplies Eq383 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_88 : ¬ FinImplies Eq383 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_89 : ¬ FinImplies Eq383 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_90 : ¬ FinImplies Eq383 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_91 : ¬ FinImplies Eq383 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_92 : ¬ FinImplies Eq383 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_93 : ¬ FinImplies Eq383 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_94 : ¬ FinImplies Eq383 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_95 : ¬ FinImplies Eq383 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_96 : ¬ FinImplies Eq383 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_97 : FinImplies Eq383 Eq374 := atomic_383_374.toFin
theorem q_101_98 : ¬ FinImplies Eq383 Eq377 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_99 : ¬ FinImplies Eq383 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_100 : ¬ FinImplies Eq383 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_101_101 : FinImplies Eq383 Eq383 := fun _ _ _ h => h
theorem q_101_102 : ¬ FinImplies Eq383 Eq384 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq383 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_101_103 : ¬ FinImplies Eq383 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq383 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_0 : FinImplies Eq384 Eq0 := (atomic_384_358.toFin.trans atomic_358_0.toFin)
theorem q_102_1 : ¬ FinImplies Eq384 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_2 : ¬ FinImplies Eq384 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_3 : ¬ FinImplies Eq384 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_4 : ¬ FinImplies Eq384 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_5 : ¬ FinImplies Eq384 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_6 : ¬ FinImplies Eq384 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_7 : ¬ FinImplies Eq384 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_8 : ¬ FinImplies Eq384 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_9 : ¬ FinImplies Eq384 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_10 : ¬ FinImplies Eq384 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_11 : ¬ FinImplies Eq384 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_12 : ¬ FinImplies Eq384 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_13 : ¬ FinImplies Eq384 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_14 : ¬ FinImplies Eq384 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_15 : ¬ FinImplies Eq384 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_16 : ¬ FinImplies Eq384 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_17 : ¬ FinImplies Eq384 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_18 : ¬ FinImplies Eq384 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_19 : ¬ FinImplies Eq384 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_20 : ¬ FinImplies Eq384 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_21 : ¬ FinImplies Eq384 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_22 : ¬ FinImplies Eq384 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_23 : ¬ FinImplies Eq384 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_24 : ¬ FinImplies Eq384 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_25 : ¬ FinImplies Eq384 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_26 : ¬ FinImplies Eq384 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_27 : ¬ FinImplies Eq384 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_28 : ¬ FinImplies Eq384 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_29 : ¬ FinImplies Eq384 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_30 : ¬ FinImplies Eq384 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_31 : ¬ FinImplies Eq384 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_32 : ¬ FinImplies Eq384 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_33 : ¬ FinImplies Eq384 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_34 : ¬ FinImplies Eq384 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_35 : ¬ FinImplies Eq384 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_36 : ¬ FinImplies Eq384 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_37 : ¬ FinImplies Eq384 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_38 : ¬ FinImplies Eq384 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_39 : ¬ FinImplies Eq384 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_40 : ¬ FinImplies Eq384 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_41 : ¬ FinImplies Eq384 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_42 : ¬ FinImplies Eq384 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_43 : ¬ FinImplies Eq384 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_44 : ¬ FinImplies Eq384 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_45 : ¬ FinImplies Eq384 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_46 : ¬ FinImplies Eq384 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_47 : ¬ FinImplies Eq384 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_48 : ¬ FinImplies Eq384 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_49 : ¬ FinImplies Eq384 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_50 : ¬ FinImplies Eq384 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_51 : ¬ FinImplies Eq384 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_52 : ¬ FinImplies Eq384 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_53 : ¬ FinImplies Eq384 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_54 : ¬ FinImplies Eq384 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_55 : ¬ FinImplies Eq384 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_56 : ¬ FinImplies Eq384 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_57 : ¬ FinImplies Eq384 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_58 : ¬ FinImplies Eq384 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_59 : ¬ FinImplies Eq384 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_60 : ¬ FinImplies Eq384 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_61 : ¬ FinImplies Eq384 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_62 : ¬ FinImplies Eq384 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_63 : ¬ FinImplies Eq384 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_64 : ¬ FinImplies Eq384 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_65 : ¬ FinImplies Eq384 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq384 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_66 : ¬ FinImplies Eq384 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_67 : ¬ FinImplies Eq384 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_68 : ¬ FinImplies Eq384 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_69 : ¬ FinImplies Eq384 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_70 : ¬ FinImplies Eq384 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_71 : ¬ FinImplies Eq384 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_72 : ¬ FinImplies Eq384 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_73 : ¬ FinImplies Eq384 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_74 : ¬ FinImplies Eq384 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_75 : ¬ FinImplies Eq384 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq384 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_76 : ¬ FinImplies Eq384 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_77 : ¬ FinImplies Eq384 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq384 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_78 : ¬ FinImplies Eq384 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_79 : ¬ FinImplies Eq384 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_80 : ¬ FinImplies Eq384 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_81 : ¬ FinImplies Eq384 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq384 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_82 : ¬ FinImplies Eq384 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_83 : ¬ FinImplies Eq384 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_84 : FinImplies Eq384 Eq358 := atomic_384_358.toFin
theorem q_102_85 : ¬ FinImplies Eq384 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_86 : ¬ FinImplies Eq384 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_87 : ¬ FinImplies Eq384 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_88 : ¬ FinImplies Eq384 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_89 : ¬ FinImplies Eq384 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_90 : ¬ FinImplies Eq384 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_91 : ¬ FinImplies Eq384 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_92 : ¬ FinImplies Eq384 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_93 : ¬ FinImplies Eq384 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_94 : ¬ FinImplies Eq384 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_95 : ¬ FinImplies Eq384 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_96 : ¬ FinImplies Eq384 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_97 : ¬ FinImplies Eq384 Eq374 := by
  intro h; have hb := @h 5 model25Magma model25_isShelf model25_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_98 : ¬ FinImplies Eq384 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq384 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_99 : ¬ FinImplies Eq384 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_100 : ¬ FinImplies Eq384 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_102_101 : ¬ FinImplies Eq384 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq384 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_102_102 : FinImplies Eq384 Eq384 := fun _ _ _ h => h
theorem q_102_103 : ¬ FinImplies Eq384 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq384 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_0 : FinImplies Eq394 Eq0 := ((atomic_394_363.toFin.trans atomic_363_358.toFin).trans atomic_358_0.toFin)
theorem q_103_1 : ¬ FinImplies Eq394 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_2 : ¬ FinImplies Eq394 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_3 : ¬ FinImplies Eq394 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_4 : ¬ FinImplies Eq394 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_5 : ¬ FinImplies Eq394 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_6 : ¬ FinImplies Eq394 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_7 : ¬ FinImplies Eq394 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_8 : ¬ FinImplies Eq394 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_9 : ¬ FinImplies Eq394 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_10 : ¬ FinImplies Eq394 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_11 : ¬ FinImplies Eq394 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_12 : ¬ FinImplies Eq394 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_13 : ¬ FinImplies Eq394 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_14 : ¬ FinImplies Eq394 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_15 : ¬ FinImplies Eq394 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_16 : ¬ FinImplies Eq394 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_17 : ¬ FinImplies Eq394 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq394 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_103_18 : ¬ FinImplies Eq394 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_19 : ¬ FinImplies Eq394 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_20 : ¬ FinImplies Eq394 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_21 : ¬ FinImplies Eq394 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_22 : ¬ FinImplies Eq394 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_23 : ¬ FinImplies Eq394 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_24 : ¬ FinImplies Eq394 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_25 : ¬ FinImplies Eq394 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_26 : ¬ FinImplies Eq394 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_27 : ¬ FinImplies Eq394 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_28 : ¬ FinImplies Eq394 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_29 : ¬ FinImplies Eq394 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_30 : ¬ FinImplies Eq394 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_31 : ¬ FinImplies Eq394 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_32 : ¬ FinImplies Eq394 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_33 : ¬ FinImplies Eq394 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_34 : ¬ FinImplies Eq394 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_35 : ¬ FinImplies Eq394 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_36 : ¬ FinImplies Eq394 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_37 : ¬ FinImplies Eq394 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_38 : ¬ FinImplies Eq394 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_39 : ¬ FinImplies Eq394 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_40 : ¬ FinImplies Eq394 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_41 : ¬ FinImplies Eq394 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_42 : ¬ FinImplies Eq394 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_43 : ¬ FinImplies Eq394 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_44 : ¬ FinImplies Eq394 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_45 : ¬ FinImplies Eq394 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_46 : ¬ FinImplies Eq394 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_47 : ¬ FinImplies Eq394 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_48 : ¬ FinImplies Eq394 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_49 : ¬ FinImplies Eq394 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_50 : ¬ FinImplies Eq394 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_51 : ¬ FinImplies Eq394 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_52 : ¬ FinImplies Eq394 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_53 : ¬ FinImplies Eq394 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_54 : ¬ FinImplies Eq394 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_55 : ¬ FinImplies Eq394 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_56 : ¬ FinImplies Eq394 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_57 : ¬ FinImplies Eq394 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_58 : ¬ FinImplies Eq394 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_59 : ¬ FinImplies Eq394 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_60 : ¬ FinImplies Eq394 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_61 : ¬ FinImplies Eq394 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_62 : ¬ FinImplies Eq394 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_63 : ¬ FinImplies Eq394 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_64 : ¬ FinImplies Eq394 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq394 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_65 : ¬ FinImplies Eq394 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_66 : ¬ FinImplies Eq394 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_67 : ¬ FinImplies Eq394 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_68 : ¬ FinImplies Eq394 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_69 : ¬ FinImplies Eq394 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_70 : ¬ FinImplies Eq394 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_71 : ¬ FinImplies Eq394 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_72 : ¬ FinImplies Eq394 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_73 : ¬ FinImplies Eq394 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_74 : ¬ FinImplies Eq394 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_75 : ¬ FinImplies Eq394 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_76 : ¬ FinImplies Eq394 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_77 : ¬ FinImplies Eq394 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_78 : ¬ FinImplies Eq394 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_79 : ¬ FinImplies Eq394 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_80 : ¬ FinImplies Eq394 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_81 : ¬ FinImplies Eq394 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_82 : ¬ FinImplies Eq394 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_83 : ¬ FinImplies Eq394 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_84 : FinImplies Eq394 Eq358 := (atomic_394_363.toFin.trans atomic_363_358.toFin)
theorem q_103_85 : ¬ FinImplies Eq394 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_86 : ¬ FinImplies Eq394 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq394 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_103_87 : ¬ FinImplies Eq394 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_88 : ¬ FinImplies Eq394 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_89 : FinImplies Eq394 Eq363 := atomic_394_363.toFin
theorem q_103_90 : ¬ FinImplies Eq394 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_91 : ¬ FinImplies Eq394 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_92 : ¬ FinImplies Eq394 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq394 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_103_93 : ¬ FinImplies Eq394 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_94 : ¬ FinImplies Eq394 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_103_95 : ¬ FinImplies Eq394 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_96 : ¬ FinImplies Eq394 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_97 : FinImplies Eq394 Eq374 := atomic_394_374.toFin
theorem q_103_98 : ¬ FinImplies Eq394 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq394 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_103_99 : ¬ FinImplies Eq394 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_100 : ¬ FinImplies Eq394 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq394 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_103_101 : ¬ FinImplies Eq394 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq394 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_103_102 : FinImplies Eq394 Eq384 := atomic_394_384.toFin
theorem q_103_103 : FinImplies Eq394 Eq394 := fun _ _ _ h => h

def qRowBool_98 (cj : Fin 104) : Bool :=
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

def qRowBool_99 (cj : Fin 104) : Bool :=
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
                true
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
                true
              else
                true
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

def qRowBool_100 (cj : Fin 104) : Bool :=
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
                true
              else
                false
            else
              if cj.val < 103 then
                false
              else
                false

def qRowBool_101 (cj : Fin 104) : Bool :=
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
                true
            else
              if cj.val < 103 then
                false
              else
                false

def qRowBool_102 (cj : Fin 104) : Bool :=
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
                true
              else
                false

def qRowBool_103 (cj : Fin 104) : Bool :=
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
                true
              else
                true

end

end SelfDistributive.QuotientMatrix
