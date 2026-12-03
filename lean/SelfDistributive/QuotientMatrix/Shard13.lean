module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 13 (classes 86..91, 624 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_86_0 : FinImplies Eq360 Eq0 := (atomic_360_358.toFin.trans atomic_358_0.toFin)
theorem q_86_1 : ¬ FinImplies Eq360 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_2 : ¬ FinImplies Eq360 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_3 : ¬ FinImplies Eq360 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_4 : ¬ FinImplies Eq360 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_5 : ¬ FinImplies Eq360 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_6 : ¬ FinImplies Eq360 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_7 : ¬ FinImplies Eq360 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_8 : ¬ FinImplies Eq360 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_9 : ¬ FinImplies Eq360 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_10 : ¬ FinImplies Eq360 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_11 : ¬ FinImplies Eq360 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_12 : ¬ FinImplies Eq360 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_13 : ¬ FinImplies Eq360 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_14 : ¬ FinImplies Eq360 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_15 : ¬ FinImplies Eq360 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_16 : ¬ FinImplies Eq360 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_17 : ¬ FinImplies Eq360 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_18 : ¬ FinImplies Eq360 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_19 : ¬ FinImplies Eq360 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_20 : ¬ FinImplies Eq360 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_21 : ¬ FinImplies Eq360 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_22 : ¬ FinImplies Eq360 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_23 : ¬ FinImplies Eq360 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_24 : ¬ FinImplies Eq360 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_25 : ¬ FinImplies Eq360 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_26 : ¬ FinImplies Eq360 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_27 : ¬ FinImplies Eq360 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_28 : ¬ FinImplies Eq360 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_29 : ¬ FinImplies Eq360 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_30 : ¬ FinImplies Eq360 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_31 : ¬ FinImplies Eq360 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_32 : ¬ FinImplies Eq360 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_33 : ¬ FinImplies Eq360 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_34 : ¬ FinImplies Eq360 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_35 : ¬ FinImplies Eq360 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_36 : ¬ FinImplies Eq360 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_37 : ¬ FinImplies Eq360 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_38 : ¬ FinImplies Eq360 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_39 : ¬ FinImplies Eq360 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_40 : ¬ FinImplies Eq360 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_41 : ¬ FinImplies Eq360 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_42 : ¬ FinImplies Eq360 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_43 : ¬ FinImplies Eq360 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_44 : ¬ FinImplies Eq360 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_45 : ¬ FinImplies Eq360 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_46 : ¬ FinImplies Eq360 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_47 : ¬ FinImplies Eq360 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_48 : ¬ FinImplies Eq360 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_49 : ¬ FinImplies Eq360 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_50 : ¬ FinImplies Eq360 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_51 : ¬ FinImplies Eq360 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_52 : ¬ FinImplies Eq360 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_53 : ¬ FinImplies Eq360 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_54 : ¬ FinImplies Eq360 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_55 : ¬ FinImplies Eq360 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_56 : ¬ FinImplies Eq360 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_57 : ¬ FinImplies Eq360 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_58 : ¬ FinImplies Eq360 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_59 : ¬ FinImplies Eq360 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_60 : ¬ FinImplies Eq360 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_61 : ¬ FinImplies Eq360 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_62 : ¬ FinImplies Eq360 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_63 : ¬ FinImplies Eq360 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_64 : ¬ FinImplies Eq360 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq360 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_65 : ¬ FinImplies Eq360 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq360 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_66 : ¬ FinImplies Eq360 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_67 : ¬ FinImplies Eq360 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_68 : ¬ FinImplies Eq360 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_69 : ¬ FinImplies Eq360 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_70 : ¬ FinImplies Eq360 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_71 : ¬ FinImplies Eq360 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_72 : ¬ FinImplies Eq360 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_73 : ¬ FinImplies Eq360 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_74 : ¬ FinImplies Eq360 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_75 : ¬ FinImplies Eq360 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_76 : ¬ FinImplies Eq360 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_77 : ¬ FinImplies Eq360 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_78 : ¬ FinImplies Eq360 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_79 : ¬ FinImplies Eq360 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_80 : ¬ FinImplies Eq360 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_81 : ¬ FinImplies Eq360 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_82 : ¬ FinImplies Eq360 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_83 : ¬ FinImplies Eq360 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_84 : FinImplies Eq360 Eq358 := atomic_360_358.toFin
theorem q_86_85 : ¬ FinImplies Eq360 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_86 : FinImplies Eq360 Eq360 := fun _ _ _ h => h
theorem q_86_87 : ¬ FinImplies Eq360 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_88 : ¬ FinImplies Eq360 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_89 : ¬ FinImplies Eq360 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_90 : ¬ FinImplies Eq360 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_91 : ¬ FinImplies Eq360 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_92 : ¬ FinImplies Eq360 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_93 : ¬ FinImplies Eq360 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_94 : ¬ FinImplies Eq360 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_95 : ¬ FinImplies Eq360 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_96 : ¬ FinImplies Eq360 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_97 : ¬ FinImplies Eq360 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq360 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_98 : ¬ FinImplies Eq360 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_99 : ¬ FinImplies Eq360 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_100 : ¬ FinImplies Eq360 Eq380 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq360 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_86_101 : ¬ FinImplies Eq360 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_102 : ¬ FinImplies Eq360 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_86_103 : ¬ FinImplies Eq360 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq360 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_0 : FinImplies Eq361 Eq0 := (atomic_361_306.toFin.trans atomic_306_0.toFin)
theorem q_87_1 : ¬ FinImplies Eq361 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_2 : ¬ FinImplies Eq361 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_3 : ¬ FinImplies Eq361 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_4 : ¬ FinImplies Eq361 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_5 : ¬ FinImplies Eq361 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_6 : ¬ FinImplies Eq361 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_7 : ¬ FinImplies Eq361 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_8 : ¬ FinImplies Eq361 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_9 : ¬ FinImplies Eq361 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_10 : ¬ FinImplies Eq361 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_11 : ¬ FinImplies Eq361 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_12 : ¬ FinImplies Eq361 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_13 : ¬ FinImplies Eq361 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_14 : ¬ FinImplies Eq361 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_15 : ¬ FinImplies Eq361 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_16 : ¬ FinImplies Eq361 Eq37 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_17 : ¬ FinImplies Eq361 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_18 : ¬ FinImplies Eq361 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_19 : ¬ FinImplies Eq361 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_20 : ¬ FinImplies Eq361 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_21 : ¬ FinImplies Eq361 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_22 : ¬ FinImplies Eq361 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_23 : ¬ FinImplies Eq361 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_24 : ¬ FinImplies Eq361 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_25 : ¬ FinImplies Eq361 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_26 : ¬ FinImplies Eq361 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_27 : ¬ FinImplies Eq361 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_28 : ¬ FinImplies Eq361 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_29 : ¬ FinImplies Eq361 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_30 : ¬ FinImplies Eq361 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_31 : ¬ FinImplies Eq361 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_32 : ¬ FinImplies Eq361 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_33 : ¬ FinImplies Eq361 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_34 : ¬ FinImplies Eq361 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_35 : ¬ FinImplies Eq361 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_36 : ¬ FinImplies Eq361 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_37 : ¬ FinImplies Eq361 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_38 : ¬ FinImplies Eq361 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_39 : ¬ FinImplies Eq361 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_40 : ¬ FinImplies Eq361 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_41 : ¬ FinImplies Eq361 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_42 : ¬ FinImplies Eq361 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_43 : ¬ FinImplies Eq361 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_44 : ¬ FinImplies Eq361 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_45 : ¬ FinImplies Eq361 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_46 : ¬ FinImplies Eq361 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_47 : ¬ FinImplies Eq361 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_48 : ¬ FinImplies Eq361 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_49 : ¬ FinImplies Eq361 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_50 : ¬ FinImplies Eq361 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_51 : ¬ FinImplies Eq361 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_52 : ¬ FinImplies Eq361 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_53 : ¬ FinImplies Eq361 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_54 : ¬ FinImplies Eq361 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_55 : ¬ FinImplies Eq361 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_56 : ¬ FinImplies Eq361 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_57 : ¬ FinImplies Eq361 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_58 : ¬ FinImplies Eq361 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_59 : ¬ FinImplies Eq361 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_60 : ¬ FinImplies Eq361 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_61 : ¬ FinImplies Eq361 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_62 : ¬ FinImplies Eq361 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_63 : ¬ FinImplies Eq361 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_64 : ¬ FinImplies Eq361 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq361 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_65 : FinImplies Eq361 Eq306 := atomic_361_306.toFin
theorem q_87_66 : ¬ FinImplies Eq361 Eq307 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_67 : ¬ FinImplies Eq361 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_68 : ¬ FinImplies Eq361 Eq309 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_69 : ¬ FinImplies Eq361 Eq310 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_70 : ¬ FinImplies Eq361 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_71 : ¬ FinImplies Eq361 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_72 : ¬ FinImplies Eq361 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_73 : ¬ FinImplies Eq361 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_74 : ¬ FinImplies Eq361 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_75 : ¬ FinImplies Eq361 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_76 : ¬ FinImplies Eq361 Eq324 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_77 : ¬ FinImplies Eq361 Eq325 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_78 : ¬ FinImplies Eq361 Eq326 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_79 : ¬ FinImplies Eq361 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_80 : ¬ FinImplies Eq361 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_81 : ¬ FinImplies Eq361 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_82 : ¬ FinImplies Eq361 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_83 : ¬ FinImplies Eq361 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_84 : FinImplies Eq361 Eq358 := atomic_361_358.toFin
theorem q_87_85 : ¬ FinImplies Eq361 Eq359 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_86 : ¬ FinImplies Eq361 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_87 : FinImplies Eq361 Eq361 := fun _ _ _ h => h
theorem q_87_88 : ¬ FinImplies Eq361 Eq362 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_89 : ¬ FinImplies Eq361 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_90 : ¬ FinImplies Eq361 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_91 : ¬ FinImplies Eq361 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_92 : ¬ FinImplies Eq361 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_93 : ¬ FinImplies Eq361 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_94 : ¬ FinImplies Eq361 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_95 : ¬ FinImplies Eq361 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_96 : ¬ FinImplies Eq361 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_87_97 : ¬ FinImplies Eq361 Eq374 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_98 : ¬ FinImplies Eq361 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_99 : ¬ FinImplies Eq361 Eq378 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_100 : ¬ FinImplies Eq361 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq361 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_101 : ¬ FinImplies Eq361 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_102 : ¬ FinImplies Eq361 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_87_103 : ¬ FinImplies Eq361 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq361 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_0 : FinImplies Eq362 Eq0 := ((atomic_362_359.toFin.trans atomic_359_358.toFin).trans atomic_358_0.toFin)
theorem q_88_1 : ¬ FinImplies Eq362 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_2 : ¬ FinImplies Eq362 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_3 : ¬ FinImplies Eq362 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_4 : ¬ FinImplies Eq362 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_5 : ¬ FinImplies Eq362 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_6 : ¬ FinImplies Eq362 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_7 : ¬ FinImplies Eq362 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_8 : ¬ FinImplies Eq362 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_9 : ¬ FinImplies Eq362 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_10 : ¬ FinImplies Eq362 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_11 : ¬ FinImplies Eq362 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_12 : ¬ FinImplies Eq362 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_13 : ¬ FinImplies Eq362 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_14 : ¬ FinImplies Eq362 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_15 : ¬ FinImplies Eq362 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_16 : ¬ FinImplies Eq362 Eq37 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_17 : ¬ FinImplies Eq362 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_18 : ¬ FinImplies Eq362 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_19 : ¬ FinImplies Eq362 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_20 : ¬ FinImplies Eq362 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_21 : ¬ FinImplies Eq362 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_22 : ¬ FinImplies Eq362 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_23 : ¬ FinImplies Eq362 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_24 : ¬ FinImplies Eq362 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_25 : ¬ FinImplies Eq362 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_26 : ¬ FinImplies Eq362 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_27 : ¬ FinImplies Eq362 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_28 : ¬ FinImplies Eq362 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_29 : ¬ FinImplies Eq362 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_30 : ¬ FinImplies Eq362 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_31 : ¬ FinImplies Eq362 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_32 : ¬ FinImplies Eq362 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_33 : ¬ FinImplies Eq362 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_34 : ¬ FinImplies Eq362 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_35 : ¬ FinImplies Eq362 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_36 : ¬ FinImplies Eq362 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_37 : ¬ FinImplies Eq362 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_38 : ¬ FinImplies Eq362 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_39 : ¬ FinImplies Eq362 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_40 : ¬ FinImplies Eq362 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_41 : ¬ FinImplies Eq362 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_42 : ¬ FinImplies Eq362 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_43 : ¬ FinImplies Eq362 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_44 : ¬ FinImplies Eq362 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_45 : ¬ FinImplies Eq362 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_46 : ¬ FinImplies Eq362 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_47 : ¬ FinImplies Eq362 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_48 : ¬ FinImplies Eq362 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_49 : ¬ FinImplies Eq362 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_50 : ¬ FinImplies Eq362 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_51 : ¬ FinImplies Eq362 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_52 : ¬ FinImplies Eq362 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_53 : ¬ FinImplies Eq362 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_54 : ¬ FinImplies Eq362 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_55 : ¬ FinImplies Eq362 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_56 : ¬ FinImplies Eq362 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_57 : ¬ FinImplies Eq362 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_58 : ¬ FinImplies Eq362 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_59 : ¬ FinImplies Eq362 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_60 : ¬ FinImplies Eq362 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_61 : ¬ FinImplies Eq362 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_62 : ¬ FinImplies Eq362 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_63 : ¬ FinImplies Eq362 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_64 : ¬ FinImplies Eq362 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq362 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_65 : FinImplies Eq362 Eq306 := (atomic_362_361.toFin.trans atomic_361_306.toFin)
theorem q_88_66 : FinImplies Eq362 Eq307 := (atomic_362_310.toFin.trans atomic_310_307.toFin)
theorem q_88_67 : FinImplies Eq362 Eq308 := ((atomic_362_310.toFin.trans atomic_310_309.toFin).trans atomic_309_308.toFin)
theorem q_88_68 : FinImplies Eq362 Eq309 := (atomic_362_310.toFin.trans atomic_310_309.toFin)
theorem q_88_69 : FinImplies Eq362 Eq310 := atomic_362_310.toFin
theorem q_88_70 : ¬ FinImplies Eq362 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_71 : ¬ FinImplies Eq362 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_72 : ¬ FinImplies Eq362 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_73 : ¬ FinImplies Eq362 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_74 : ¬ FinImplies Eq362 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_75 : ¬ FinImplies Eq362 Eq322 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_76 : ¬ FinImplies Eq362 Eq324 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_77 : ¬ FinImplies Eq362 Eq325 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_78 : ¬ FinImplies Eq362 Eq326 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_79 : ¬ FinImplies Eq362 Eq328 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_80 : ¬ FinImplies Eq362 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_81 : ¬ FinImplies Eq362 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_82 : ¬ FinImplies Eq362 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_83 : ¬ FinImplies Eq362 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_84 : FinImplies Eq362 Eq358 := (atomic_362_359.toFin.trans atomic_359_358.toFin)
theorem q_88_85 : FinImplies Eq362 Eq359 := atomic_362_359.toFin
theorem q_88_86 : FinImplies Eq362 Eq360 := atomic_362_360.toFin
theorem q_88_87 : FinImplies Eq362 Eq361 := atomic_362_361.toFin
theorem q_88_88 : FinImplies Eq362 Eq362 := fun _ _ _ h => h
theorem q_88_89 : ¬ FinImplies Eq362 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_90 : ¬ FinImplies Eq362 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_91 : ¬ FinImplies Eq362 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_92 : ¬ FinImplies Eq362 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_93 : ¬ FinImplies Eq362 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_94 : ¬ FinImplies Eq362 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_95 : ¬ FinImplies Eq362 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_96 : ¬ FinImplies Eq362 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_97 : ¬ FinImplies Eq362 Eq374 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_98 : ¬ FinImplies Eq362 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_99 : ¬ FinImplies Eq362 Eq378 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_100 : ¬ FinImplies Eq362 Eq380 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_88_101 : ¬ FinImplies Eq362 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_102 : ¬ FinImplies Eq362 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_88_103 : ¬ FinImplies Eq362 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq362 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_0 : FinImplies Eq363 Eq0 := (atomic_363_358.toFin.trans atomic_358_0.toFin)
theorem q_89_1 : ¬ FinImplies Eq363 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_2 : ¬ FinImplies Eq363 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_3 : ¬ FinImplies Eq363 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_4 : ¬ FinImplies Eq363 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_5 : ¬ FinImplies Eq363 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_6 : ¬ FinImplies Eq363 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_7 : ¬ FinImplies Eq363 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_8 : ¬ FinImplies Eq363 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_9 : ¬ FinImplies Eq363 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_10 : ¬ FinImplies Eq363 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_11 : ¬ FinImplies Eq363 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_12 : ¬ FinImplies Eq363 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_13 : ¬ FinImplies Eq363 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_14 : ¬ FinImplies Eq363 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_15 : ¬ FinImplies Eq363 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_16 : ¬ FinImplies Eq363 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_17 : ¬ FinImplies Eq363 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq363 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_89_18 : ¬ FinImplies Eq363 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_19 : ¬ FinImplies Eq363 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_20 : ¬ FinImplies Eq363 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_21 : ¬ FinImplies Eq363 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_22 : ¬ FinImplies Eq363 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_23 : ¬ FinImplies Eq363 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_24 : ¬ FinImplies Eq363 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_25 : ¬ FinImplies Eq363 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_26 : ¬ FinImplies Eq363 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_27 : ¬ FinImplies Eq363 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_28 : ¬ FinImplies Eq363 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_29 : ¬ FinImplies Eq363 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_30 : ¬ FinImplies Eq363 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_31 : ¬ FinImplies Eq363 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_32 : ¬ FinImplies Eq363 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_33 : ¬ FinImplies Eq363 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_34 : ¬ FinImplies Eq363 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_35 : ¬ FinImplies Eq363 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_36 : ¬ FinImplies Eq363 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_37 : ¬ FinImplies Eq363 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_38 : ¬ FinImplies Eq363 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_39 : ¬ FinImplies Eq363 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_40 : ¬ FinImplies Eq363 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_41 : ¬ FinImplies Eq363 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_42 : ¬ FinImplies Eq363 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_43 : ¬ FinImplies Eq363 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_44 : ¬ FinImplies Eq363 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_45 : ¬ FinImplies Eq363 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_46 : ¬ FinImplies Eq363 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_47 : ¬ FinImplies Eq363 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_48 : ¬ FinImplies Eq363 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_49 : ¬ FinImplies Eq363 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_50 : ¬ FinImplies Eq363 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_51 : ¬ FinImplies Eq363 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_52 : ¬ FinImplies Eq363 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_53 : ¬ FinImplies Eq363 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_54 : ¬ FinImplies Eq363 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_55 : ¬ FinImplies Eq363 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_56 : ¬ FinImplies Eq363 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_57 : ¬ FinImplies Eq363 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_58 : ¬ FinImplies Eq363 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_59 : ¬ FinImplies Eq363 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_60 : ¬ FinImplies Eq363 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_61 : ¬ FinImplies Eq363 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_62 : ¬ FinImplies Eq363 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_63 : ¬ FinImplies Eq363 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_64 : ¬ FinImplies Eq363 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq363 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_65 : ¬ FinImplies Eq363 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_66 : ¬ FinImplies Eq363 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_67 : ¬ FinImplies Eq363 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_68 : ¬ FinImplies Eq363 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_69 : ¬ FinImplies Eq363 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_70 : ¬ FinImplies Eq363 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_71 : ¬ FinImplies Eq363 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_72 : ¬ FinImplies Eq363 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_73 : ¬ FinImplies Eq363 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_74 : ¬ FinImplies Eq363 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_75 : ¬ FinImplies Eq363 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_76 : ¬ FinImplies Eq363 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_77 : ¬ FinImplies Eq363 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_78 : ¬ FinImplies Eq363 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_79 : ¬ FinImplies Eq363 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_80 : ¬ FinImplies Eq363 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_81 : ¬ FinImplies Eq363 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_82 : ¬ FinImplies Eq363 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_83 : ¬ FinImplies Eq363 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_84 : FinImplies Eq363 Eq358 := atomic_363_358.toFin
theorem q_89_85 : ¬ FinImplies Eq363 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_86 : ¬ FinImplies Eq363 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq363 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_89_87 : ¬ FinImplies Eq363 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_88 : ¬ FinImplies Eq363 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_89 : FinImplies Eq363 Eq363 := fun _ _ _ h => h
theorem q_89_90 : ¬ FinImplies Eq363 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_91 : ¬ FinImplies Eq363 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_92 : ¬ FinImplies Eq363 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq363 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_89_93 : ¬ FinImplies Eq363 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_94 : ¬ FinImplies Eq363 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_89_95 : ¬ FinImplies Eq363 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_96 : ¬ FinImplies Eq363 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_97 : ¬ FinImplies Eq363 Eq374 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_98 : ¬ FinImplies Eq363 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq363 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_89_99 : ¬ FinImplies Eq363 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_100 : ¬ FinImplies Eq363 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq363 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_89_101 : ¬ FinImplies Eq363 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_102 : ¬ FinImplies Eq363 Eq384 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_89_103 : ¬ FinImplies Eq363 Eq394 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq363 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_90_0 : FinImplies Eq364 Eq0 := (atomic_364_358.toFin.trans atomic_358_0.toFin)
theorem q_90_1 : ¬ FinImplies Eq364 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_2 : ¬ FinImplies Eq364 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_3 : ¬ FinImplies Eq364 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_4 : ¬ FinImplies Eq364 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_5 : ¬ FinImplies Eq364 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_6 : ¬ FinImplies Eq364 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_7 : ¬ FinImplies Eq364 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_8 : ¬ FinImplies Eq364 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_9 : ¬ FinImplies Eq364 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_10 : ¬ FinImplies Eq364 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_11 : ¬ FinImplies Eq364 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_12 : ¬ FinImplies Eq364 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_13 : ¬ FinImplies Eq364 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_14 : ¬ FinImplies Eq364 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_15 : ¬ FinImplies Eq364 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_16 : ¬ FinImplies Eq364 Eq37 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_17 : ¬ FinImplies Eq364 Eq38 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_18 : ¬ FinImplies Eq364 Eq39 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_19 : ¬ FinImplies Eq364 Eq40 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_20 : ¬ FinImplies Eq364 Eq42 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq364 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_90_21 : ¬ FinImplies Eq364 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_22 : ¬ FinImplies Eq364 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_23 : ¬ FinImplies Eq364 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_24 : ¬ FinImplies Eq364 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_25 : ¬ FinImplies Eq364 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_26 : ¬ FinImplies Eq364 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_27 : ¬ FinImplies Eq364 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_28 : ¬ FinImplies Eq364 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_29 : ¬ FinImplies Eq364 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_30 : ¬ FinImplies Eq364 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_31 : ¬ FinImplies Eq364 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_32 : ¬ FinImplies Eq364 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_33 : ¬ FinImplies Eq364 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_34 : ¬ FinImplies Eq364 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_35 : ¬ FinImplies Eq364 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_36 : ¬ FinImplies Eq364 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_37 : ¬ FinImplies Eq364 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_38 : ¬ FinImplies Eq364 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_39 : ¬ FinImplies Eq364 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_40 : ¬ FinImplies Eq364 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_41 : ¬ FinImplies Eq364 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_42 : ¬ FinImplies Eq364 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_43 : ¬ FinImplies Eq364 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_44 : ¬ FinImplies Eq364 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_45 : ¬ FinImplies Eq364 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_46 : ¬ FinImplies Eq364 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_47 : ¬ FinImplies Eq364 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_48 : ¬ FinImplies Eq364 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_49 : ¬ FinImplies Eq364 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_50 : ¬ FinImplies Eq364 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_51 : ¬ FinImplies Eq364 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_52 : ¬ FinImplies Eq364 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_53 : ¬ FinImplies Eq364 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_54 : ¬ FinImplies Eq364 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_55 : ¬ FinImplies Eq364 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_56 : ¬ FinImplies Eq364 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_57 : ¬ FinImplies Eq364 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_58 : ¬ FinImplies Eq364 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_59 : ¬ FinImplies Eq364 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_60 : ¬ FinImplies Eq364 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_61 : ¬ FinImplies Eq364 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_62 : ¬ FinImplies Eq364 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_63 : ¬ FinImplies Eq364 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_64 : ¬ FinImplies Eq364 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq364 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_65 : FinImplies Eq364 Eq306 := (atomic_364_312.toFin.trans atomic_312_306.toFin)
theorem q_90_66 : ¬ FinImplies Eq364 Eq307 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_67 : ¬ FinImplies Eq364 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_68 : ¬ FinImplies Eq364 Eq309 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_69 : ¬ FinImplies Eq364 Eq310 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_70 : ¬ FinImplies Eq364 Eq311 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_71 : FinImplies Eq364 Eq312 := atomic_364_312.toFin
theorem q_90_72 : ¬ FinImplies Eq364 Eq313 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_73 : ¬ FinImplies Eq364 Eq314 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_74 : ¬ FinImplies Eq364 Eq317 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_75 : ¬ FinImplies Eq364 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_76 : ¬ FinImplies Eq364 Eq324 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_77 : ¬ FinImplies Eq364 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq364 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_78 : ¬ FinImplies Eq364 Eq326 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_79 : ¬ FinImplies Eq364 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_80 : ¬ FinImplies Eq364 Eq331 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq364 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_81 : ¬ FinImplies Eq364 Eq332 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_82 : ¬ FinImplies Eq364 Eq334 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_83 : ¬ FinImplies Eq364 Eq335 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_84 : FinImplies Eq364 Eq358 := atomic_364_358.toFin
theorem q_90_85 : ¬ FinImplies Eq364 Eq359 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_86 : ¬ FinImplies Eq364 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_87 : ¬ FinImplies Eq364 Eq361 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq364 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_88 : ¬ FinImplies Eq364 Eq362 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_89 : ¬ FinImplies Eq364 Eq363 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_90 : FinImplies Eq364 Eq364 := fun _ _ _ h => h
theorem q_90_91 : ¬ FinImplies Eq364 Eq365 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_92 : ¬ FinImplies Eq364 Eq366 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_93 : ¬ FinImplies Eq364 Eq367 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_94 : ¬ FinImplies Eq364 Eq369 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_95 : ¬ FinImplies Eq364 Eq370 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_96 : ¬ FinImplies Eq364 Eq371 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_90_97 : ¬ FinImplies Eq364 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq364 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_98 : ¬ FinImplies Eq364 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_99 : ¬ FinImplies Eq364 Eq378 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_100 : ¬ FinImplies Eq364 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_101 : ¬ FinImplies Eq364 Eq383 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_102 : ¬ FinImplies Eq364 Eq384 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_90_103 : ¬ FinImplies Eq364 Eq394 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq364 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_0 : FinImplies Eq365 Eq0 := (((atomic_365_362.toFin.trans atomic_362_359.toFin).trans atomic_359_358.toFin).trans atomic_358_0.toFin)
theorem q_91_1 : ¬ FinImplies Eq365 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_2 : ¬ FinImplies Eq365 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_3 : ¬ FinImplies Eq365 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_4 : ¬ FinImplies Eq365 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_5 : ¬ FinImplies Eq365 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_6 : ¬ FinImplies Eq365 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_7 : ¬ FinImplies Eq365 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_8 : ¬ FinImplies Eq365 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_9 : ¬ FinImplies Eq365 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_10 : ¬ FinImplies Eq365 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_11 : ¬ FinImplies Eq365 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_12 : ¬ FinImplies Eq365 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_13 : ¬ FinImplies Eq365 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_14 : ¬ FinImplies Eq365 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_15 : ¬ FinImplies Eq365 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_16 : ¬ FinImplies Eq365 Eq37 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_17 : ¬ FinImplies Eq365 Eq38 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_18 : FinImplies Eq365 Eq39 := (((atomic_365_370.toFin.trans atomic_370_367.toFin).trans atomicFin_367_313).trans atomic_313_39.toFin)
theorem q_91_19 : ¬ FinImplies Eq365 Eq40 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_20 : ¬ FinImplies Eq365 Eq42 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_21 : ¬ FinImplies Eq365 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_22 : ¬ FinImplies Eq365 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_23 : ¬ FinImplies Eq365 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_24 : ¬ FinImplies Eq365 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_25 : ¬ FinImplies Eq365 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_26 : ¬ FinImplies Eq365 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_27 : ¬ FinImplies Eq365 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_28 : ¬ FinImplies Eq365 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_29 : ¬ FinImplies Eq365 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_30 : ¬ FinImplies Eq365 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_31 : ¬ FinImplies Eq365 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_32 : ¬ FinImplies Eq365 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_33 : ¬ FinImplies Eq365 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_34 : ¬ FinImplies Eq365 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_35 : ¬ FinImplies Eq365 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_36 : ¬ FinImplies Eq365 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_37 : ¬ FinImplies Eq365 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_38 : ¬ FinImplies Eq365 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_39 : ¬ FinImplies Eq365 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_40 : ¬ FinImplies Eq365 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_41 : ¬ FinImplies Eq365 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_42 : ¬ FinImplies Eq365 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_43 : ¬ FinImplies Eq365 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_44 : ¬ FinImplies Eq365 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_45 : ¬ FinImplies Eq365 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_46 : ¬ FinImplies Eq365 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_47 : ¬ FinImplies Eq365 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_48 : ¬ FinImplies Eq365 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_49 : ¬ FinImplies Eq365 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_50 : ¬ FinImplies Eq365 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_51 : ¬ FinImplies Eq365 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_52 : ¬ FinImplies Eq365 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_53 : ¬ FinImplies Eq365 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_54 : ¬ FinImplies Eq365 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_55 : ¬ FinImplies Eq365 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_56 : ¬ FinImplies Eq365 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_57 : ¬ FinImplies Eq365 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_58 : ¬ FinImplies Eq365 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_59 : ¬ FinImplies Eq365 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_60 : ¬ FinImplies Eq365 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_61 : ¬ FinImplies Eq365 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_62 : ¬ FinImplies Eq365 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_63 : ¬ FinImplies Eq365 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_64 : ¬ FinImplies Eq365 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq365 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_65 : FinImplies Eq365 Eq306 := ((atomic_365_362.toFin.trans atomic_362_361.toFin).trans atomic_361_306.toFin)
theorem q_91_66 : FinImplies Eq365 Eq307 := ((atomic_365_362.toFin.trans atomic_362_310.toFin).trans atomic_310_307.toFin)
theorem q_91_67 : FinImplies Eq365 Eq308 := (((atomic_365_362.toFin.trans atomic_362_310.toFin).trans atomic_310_309.toFin).trans atomic_309_308.toFin)
theorem q_91_68 : FinImplies Eq365 Eq309 := ((atomic_365_362.toFin.trans atomic_362_310.toFin).trans atomic_310_309.toFin)
theorem q_91_69 : FinImplies Eq365 Eq310 := (atomic_365_362.toFin.trans atomic_362_310.toFin)
theorem q_91_70 : FinImplies Eq365 Eq311 := ((((atomic_365_370.toFin.trans atomic_370_367.toFin).trans atomicFin_367_313).trans atomic_313_39.toFin).trans atomic_39_311.toFin)
theorem q_91_71 : FinImplies Eq365 Eq312 := ((atomic_365_370.toFin.trans atomic_370_364.toFin).trans atomic_364_312.toFin)
theorem q_91_72 : FinImplies Eq365 Eq313 := ((atomic_365_370.toFin.trans atomic_370_367.toFin).trans atomicFin_367_313)
theorem q_91_73 : FinImplies Eq365 Eq314 := ((((atomic_365_370.toFin.trans atomic_370_367.toFin).trans atomicFin_367_313).trans atomic_313_317.toFin).trans atomic_317_314.toFin)
theorem q_91_74 : FinImplies Eq365 Eq317 := (((atomic_365_370.toFin.trans atomic_370_367.toFin).trans atomicFin_367_313).trans atomic_313_317.toFin)
theorem q_91_75 : ¬ FinImplies Eq365 Eq322 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_76 : ¬ FinImplies Eq365 Eq324 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_77 : ¬ FinImplies Eq365 Eq325 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_78 : ¬ FinImplies Eq365 Eq326 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_79 : ¬ FinImplies Eq365 Eq328 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_80 : ¬ FinImplies Eq365 Eq331 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_81 : ¬ FinImplies Eq365 Eq332 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_82 : ¬ FinImplies Eq365 Eq334 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_83 : ¬ FinImplies Eq365 Eq335 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_84 : FinImplies Eq365 Eq358 := ((atomic_365_362.toFin.trans atomic_362_359.toFin).trans atomic_359_358.toFin)
theorem q_91_85 : FinImplies Eq365 Eq359 := (atomic_365_362.toFin.trans atomic_362_359.toFin)
theorem q_91_86 : FinImplies Eq365 Eq360 := (atomic_365_362.toFin.trans atomic_362_360.toFin)
theorem q_91_87 : FinImplies Eq365 Eq361 := (atomic_365_362.toFin.trans atomic_362_361.toFin)
theorem q_91_88 : FinImplies Eq365 Eq362 := atomic_365_362.toFin
theorem q_91_89 : FinImplies Eq365 Eq363 := (atomic_365_369.toFin.trans atomic_369_363.toFin)
theorem q_91_90 : FinImplies Eq365 Eq364 := (atomic_365_370.toFin.trans atomic_370_364.toFin)
theorem q_91_91 : FinImplies Eq365 Eq365 := fun _ _ _ h => h
theorem q_91_92 : FinImplies Eq365 Eq366 := (atomic_365_369.toFin.trans atomic_369_366.toFin)
theorem q_91_93 : FinImplies Eq365 Eq367 := (atomic_365_370.toFin.trans atomic_370_367.toFin)
theorem q_91_94 : FinImplies Eq365 Eq369 := atomic_365_369.toFin
theorem q_91_95 : FinImplies Eq365 Eq370 := atomic_365_370.toFin
theorem q_91_96 : FinImplies Eq365 Eq371 := atomic_365_371.toFin
theorem q_91_97 : ¬ FinImplies Eq365 Eq374 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_98 : ¬ FinImplies Eq365 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_99 : ¬ FinImplies Eq365 Eq378 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_100 : ¬ FinImplies Eq365 Eq380 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_91_101 : ¬ FinImplies Eq365 Eq383 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_102 : ¬ FinImplies Eq365 Eq384 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_91_103 : ¬ FinImplies Eq365 Eq394 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq365 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)

def qRowBool_86 (cj : Fin 104) : Bool :=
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

def qRowBool_87 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_88 (cj : Fin 104) : Bool :=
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

def qRowBool_89 (cj : Fin 104) : Bool :=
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

def qRowBool_90 (cj : Fin 104) : Bool :=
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
              true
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
                true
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

def qRowBool_91 (cj : Fin 104) : Bool :=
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
                true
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

end

end SelfDistributive.QuotientMatrix
