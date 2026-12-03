module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 05 (classes 35..41, 728 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_35_0 : FinImplies Eq103 Eq0 := ((atomic_103_7.toFin.trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_35_1 : ¬ FinImplies Eq103 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_2 : ¬ FinImplies Eq103 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_3 : ¬ FinImplies Eq103 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_4 : ¬ FinImplies Eq103 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_5 : FinImplies Eq103 Eq7 := atomic_103_7.toFin
theorem q_35_6 : ¬ FinImplies Eq103 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_7 : ¬ FinImplies Eq103 Eq9 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq103 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_35_8 : ¬ FinImplies Eq103 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_9 : ¬ FinImplies Eq103 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_10 : ¬ FinImplies Eq103 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_11 : ¬ FinImplies Eq103 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_12 : ¬ FinImplies Eq103 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_13 : ¬ FinImplies Eq103 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_14 : ¬ FinImplies Eq103 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_15 : ¬ FinImplies Eq103 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_16 : ¬ FinImplies Eq103 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_17 : ¬ FinImplies Eq103 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_18 : ¬ FinImplies Eq103 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_19 : ¬ FinImplies Eq103 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_20 : ¬ FinImplies Eq103 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_21 : ¬ FinImplies Eq103 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_22 : ¬ FinImplies Eq103 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_23 : ¬ FinImplies Eq103 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_24 : ¬ FinImplies Eq103 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_25 : ¬ FinImplies Eq103 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_26 : ¬ FinImplies Eq103 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_27 : ¬ FinImplies Eq103 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_28 : ¬ FinImplies Eq103 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_29 : ¬ FinImplies Eq103 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_30 : ¬ FinImplies Eq103 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_31 : ¬ FinImplies Eq103 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_32 : ¬ FinImplies Eq103 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_33 : ¬ FinImplies Eq103 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq103 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_35_34 : ¬ FinImplies Eq103 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_35 : FinImplies Eq103 Eq103 := fun _ _ _ h => h
theorem q_35_36 : ¬ FinImplies Eq103 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_37 : ¬ FinImplies Eq103 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_38 : ¬ FinImplies Eq103 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_39 : ¬ FinImplies Eq103 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_40 : ¬ FinImplies Eq103 Eq158 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq103 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_35_41 : ¬ FinImplies Eq103 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_42 : ¬ FinImplies Eq103 Eq161 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq103 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_43 : ¬ FinImplies Eq103 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_44 : ¬ FinImplies Eq103 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_45 : ¬ FinImplies Eq103 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_46 : ¬ FinImplies Eq103 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_47 : ¬ FinImplies Eq103 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_48 : ¬ FinImplies Eq103 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_49 : ¬ FinImplies Eq103 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_50 : ¬ FinImplies Eq103 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_51 : ¬ FinImplies Eq103 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_52 : ¬ FinImplies Eq103 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_53 : ¬ FinImplies Eq103 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_54 : ¬ FinImplies Eq103 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_55 : ¬ FinImplies Eq103 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_56 : ¬ FinImplies Eq103 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_57 : ¬ FinImplies Eq103 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_58 : ¬ FinImplies Eq103 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_59 : ¬ FinImplies Eq103 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_60 : ¬ FinImplies Eq103 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_61 : ¬ FinImplies Eq103 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_62 : ¬ FinImplies Eq103 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_63 : ¬ FinImplies Eq103 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_64 : ¬ FinImplies Eq103 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_65 : ¬ FinImplies Eq103 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_66 : ¬ FinImplies Eq103 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_67 : ¬ FinImplies Eq103 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_68 : ¬ FinImplies Eq103 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_69 : ¬ FinImplies Eq103 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_70 : ¬ FinImplies Eq103 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_71 : ¬ FinImplies Eq103 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_72 : ¬ FinImplies Eq103 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_73 : ¬ FinImplies Eq103 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_74 : ¬ FinImplies Eq103 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_75 : ¬ FinImplies Eq103 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_76 : ¬ FinImplies Eq103 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_77 : ¬ FinImplies Eq103 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_78 : ¬ FinImplies Eq103 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_79 : ¬ FinImplies Eq103 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_80 : ¬ FinImplies Eq103 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_81 : ¬ FinImplies Eq103 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_82 : ¬ FinImplies Eq103 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_83 : ¬ FinImplies Eq103 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_84 : FinImplies Eq103 Eq358 := (atomic_103_7.toFin.trans atomic_7_358.toFin)
theorem q_35_85 : ¬ FinImplies Eq103 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_86 : ¬ FinImplies Eq103 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq103 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_35_87 : ¬ FinImplies Eq103 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_88 : ¬ FinImplies Eq103 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_89 : ¬ FinImplies Eq103 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_90 : ¬ FinImplies Eq103 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_91 : ¬ FinImplies Eq103 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_92 : ¬ FinImplies Eq103 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_93 : ¬ FinImplies Eq103 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_94 : ¬ FinImplies Eq103 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_95 : ¬ FinImplies Eq103 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_96 : ¬ FinImplies Eq103 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_97 : ¬ FinImplies Eq103 Eq374 := by
  intro h; have hb := @h 5 model25Magma model25_isShelf model25_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_98 : ¬ FinImplies Eq103 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq103 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_35_99 : ¬ FinImplies Eq103 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_100 : ¬ FinImplies Eq103 Eq380 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_35_101 : ¬ FinImplies Eq103 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_102 : ¬ FinImplies Eq103 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_35_103 : ¬ FinImplies Eq103 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq103 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_0 : FinImplies Eq116 Eq0 := ((atomic_116_7.toFin.trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_36_1 : ¬ FinImplies Eq116 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_2 : ¬ FinImplies Eq116 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_3 : ¬ FinImplies Eq116 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_4 : ¬ FinImplies Eq116 Eq4 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_5 : FinImplies Eq116 Eq7 := atomic_116_7.toFin
theorem q_36_6 : ¬ FinImplies Eq116 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_7 : ¬ FinImplies Eq116 Eq9 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_8 : ¬ FinImplies Eq116 Eq12 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_9 : ¬ FinImplies Eq116 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_10 : ¬ FinImplies Eq116 Eq15 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_11 : ¬ FinImplies Eq116 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_12 : ¬ FinImplies Eq116 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_13 : ¬ FinImplies Eq116 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_14 : ¬ FinImplies Eq116 Eq27 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_15 : ¬ FinImplies Eq116 Eq30 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_16 : ¬ FinImplies Eq116 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_17 : ¬ FinImplies Eq116 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_18 : ¬ FinImplies Eq116 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_19 : ¬ FinImplies Eq116 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_20 : ¬ FinImplies Eq116 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_21 : ¬ FinImplies Eq116 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_22 : ¬ FinImplies Eq116 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_23 : ¬ FinImplies Eq116 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_24 : ¬ FinImplies Eq116 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_25 : ¬ FinImplies Eq116 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_26 : ¬ FinImplies Eq116 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_27 : ¬ FinImplies Eq116 Eq61 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_28 : ¬ FinImplies Eq116 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_29 : ¬ FinImplies Eq116 Eq64 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_30 : ¬ FinImplies Eq116 Eq71 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_31 : ¬ FinImplies Eq116 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_32 : ¬ FinImplies Eq116 Eq74 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_33 : ¬ FinImplies Eq116 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_34 : ¬ FinImplies Eq116 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_35 : ¬ FinImplies Eq116 Eq103 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_36 : FinImplies Eq116 Eq116 := fun _ _ _ h => h
theorem q_36_37 : ¬ FinImplies Eq116 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_38 : ¬ FinImplies Eq116 Eq123 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_39 : ¬ FinImplies Eq116 Eq137 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_40 : ¬ FinImplies Eq116 Eq158 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_41 : ¬ FinImplies Eq116 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_42 : ¬ FinImplies Eq116 Eq161 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_43 : ¬ FinImplies Eq116 Eq165 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_44 : ¬ FinImplies Eq116 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_45 : ¬ FinImplies Eq116 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_46 : ¬ FinImplies Eq116 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_47 : ¬ FinImplies Eq116 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_48 : ¬ FinImplies Eq116 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_49 : ¬ FinImplies Eq116 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_50 : ¬ FinImplies Eq116 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_51 : ¬ FinImplies Eq116 Eq217 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_52 : ¬ FinImplies Eq116 Eq220 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_53 : ¬ FinImplies Eq116 Eq223 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_54 : ¬ FinImplies Eq116 Eq227 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_55 : ¬ FinImplies Eq116 Eq230 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_56 : ¬ FinImplies Eq116 Eq237 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_57 : ¬ FinImplies Eq116 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_58 : ¬ FinImplies Eq116 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_59 : ¬ FinImplies Eq116 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_60 : ¬ FinImplies Eq116 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_61 : ¬ FinImplies Eq116 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_62 : ¬ FinImplies Eq116 Eq269 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_63 : ¬ FinImplies Eq116 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_64 : ¬ FinImplies Eq116 Eq272 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_65 : ¬ FinImplies Eq116 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_66 : ¬ FinImplies Eq116 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_67 : ¬ FinImplies Eq116 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_68 : ¬ FinImplies Eq116 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_69 : ¬ FinImplies Eq116 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_70 : ¬ FinImplies Eq116 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_71 : ¬ FinImplies Eq116 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_72 : ¬ FinImplies Eq116 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_73 : ¬ FinImplies Eq116 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_74 : ¬ FinImplies Eq116 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_75 : ¬ FinImplies Eq116 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_76 : ¬ FinImplies Eq116 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_77 : ¬ FinImplies Eq116 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_78 : ¬ FinImplies Eq116 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_79 : ¬ FinImplies Eq116 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_80 : ¬ FinImplies Eq116 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_81 : ¬ FinImplies Eq116 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_82 : ¬ FinImplies Eq116 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_83 : ¬ FinImplies Eq116 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_84 : FinImplies Eq116 Eq358 := (atomic_116_7.toFin.trans atomic_7_358.toFin)
theorem q_36_85 : ¬ FinImplies Eq116 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_86 : ¬ FinImplies Eq116 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_87 : ¬ FinImplies Eq116 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_88 : ¬ FinImplies Eq116 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_89 : ¬ FinImplies Eq116 Eq363 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_90 : ¬ FinImplies Eq116 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_91 : ¬ FinImplies Eq116 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_92 : ¬ FinImplies Eq116 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_93 : ¬ FinImplies Eq116 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_94 : ¬ FinImplies Eq116 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_95 : ¬ FinImplies Eq116 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_96 : ¬ FinImplies Eq116 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_97 : FinImplies Eq116 Eq374 := atomic_116_374.toFin
theorem q_36_98 : ¬ FinImplies Eq116 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_36_99 : ¬ FinImplies Eq116 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_100 : ¬ FinImplies Eq116 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_36_101 : ¬ FinImplies Eq116 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_102 : ¬ FinImplies Eq116 Eq384 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq116 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_36_103 : ¬ FinImplies Eq116 Eq394 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq116 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_0 : FinImplies Eq117 Eq0 := (((atomic_117_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_37_1 : ¬ FinImplies Eq117 Eq1 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_2 : FinImplies Eq117 Eq2 := atomic_117_2.toFin
theorem q_37_3 : ¬ FinImplies Eq117 Eq3 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_4 : ¬ FinImplies Eq117 Eq4 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_5 : FinImplies Eq117 Eq7 := (atomic_117_2.toFin.trans atomic_2_7.toFin)
theorem q_37_6 : ¬ FinImplies Eq117 Eq8 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_7 : ¬ FinImplies Eq117 Eq9 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_8 : ¬ FinImplies Eq117 Eq12 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_9 : ¬ FinImplies Eq117 Eq13 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_10 : ¬ FinImplies Eq117 Eq15 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_11 : FinImplies Eq117 Eq22 := (atomic_117_2.toFin.trans atomic_2_22.toFin)
theorem q_37_12 : ¬ FinImplies Eq117 Eq24 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_13 : ¬ FinImplies Eq117 Eq25 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_14 : ¬ FinImplies Eq117 Eq27 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_15 : ¬ FinImplies Eq117 Eq30 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_16 : ¬ FinImplies Eq117 Eq37 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_17 : ¬ FinImplies Eq117 Eq38 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_18 : ¬ FinImplies Eq117 Eq39 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_19 : ¬ FinImplies Eq117 Eq40 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_20 : ¬ FinImplies Eq117 Eq42 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_21 : FinImplies Eq117 Eq46 := (atomic_117_2.toFin.trans atomic_2_46.toFin)
theorem q_37_22 : ¬ FinImplies Eq117 Eq47 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_23 : ¬ FinImplies Eq117 Eq48 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_24 : ¬ FinImplies Eq117 Eq51 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_25 : ¬ FinImplies Eq117 Eq52 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_26 : ¬ FinImplies Eq117 Eq54 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_27 : ¬ FinImplies Eq117 Eq61 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_28 : ¬ FinImplies Eq117 Eq62 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_29 : ¬ FinImplies Eq117 Eq64 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_30 : ¬ FinImplies Eq117 Eq71 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_31 : ¬ FinImplies Eq117 Eq72 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_32 : ¬ FinImplies Eq117 Eq74 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_33 : ¬ FinImplies Eq117 Eq100 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_34 : ¬ FinImplies Eq117 Eq101 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_35 : ¬ FinImplies Eq117 Eq103 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_36 : ¬ FinImplies Eq117 Eq116 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_37 : FinImplies Eq117 Eq117 := fun _ _ _ h => h
theorem q_37_38 : ¬ FinImplies Eq117 Eq123 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_39 : ¬ FinImplies Eq117 Eq137 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_40 : ¬ FinImplies Eq117 Eq158 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_41 : ¬ FinImplies Eq117 Eq160 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_42 : ¬ FinImplies Eq117 Eq161 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_43 : ¬ FinImplies Eq117 Eq165 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_44 : ¬ FinImplies Eq117 Eq166 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_45 : FinImplies Eq117 Eq202 := ((atomic_117_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_37_46 : ¬ FinImplies Eq117 Eq204 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_47 : ¬ FinImplies Eq117 Eq205 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_48 : ¬ FinImplies Eq117 Eq207 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_49 : ¬ FinImplies Eq117 Eq208 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_50 : ¬ FinImplies Eq117 Eq210 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_51 : ¬ FinImplies Eq117 Eq217 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_52 : ¬ FinImplies Eq117 Eq220 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_53 : ¬ FinImplies Eq117 Eq223 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_54 : ¬ FinImplies Eq117 Eq227 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_55 : ¬ FinImplies Eq117 Eq230 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_56 : ¬ FinImplies Eq117 Eq237 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_57 : ¬ FinImplies Eq117 Eq256 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_58 : ¬ FinImplies Eq117 Eq259 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_59 : ¬ FinImplies Eq117 Eq262 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_60 : ¬ FinImplies Eq117 Eq263 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_61 : ¬ FinImplies Eq117 Eq265 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_62 : ¬ FinImplies Eq117 Eq269 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_63 : ¬ FinImplies Eq117 Eq270 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_64 : ¬ FinImplies Eq117 Eq272 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_65 : FinImplies Eq117 Eq306 := ((atomic_117_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_37_66 : ¬ FinImplies Eq117 Eq307 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_67 : ¬ FinImplies Eq117 Eq308 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_68 : ¬ FinImplies Eq117 Eq309 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_69 : ¬ FinImplies Eq117 Eq310 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_70 : ¬ FinImplies Eq117 Eq311 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_71 : ¬ FinImplies Eq117 Eq312 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_72 : ¬ FinImplies Eq117 Eq313 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_73 : ¬ FinImplies Eq117 Eq314 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_74 : ¬ FinImplies Eq117 Eq317 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_75 : ¬ FinImplies Eq117 Eq322 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_76 : ¬ FinImplies Eq117 Eq324 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_77 : FinImplies Eq117 Eq325 := (atomic_117_2.toFin.trans atomic_2_325.toFin)
theorem q_37_78 : ¬ FinImplies Eq117 Eq326 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_79 : ¬ FinImplies Eq117 Eq328 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_80 : ¬ FinImplies Eq117 Eq331 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_81 : ¬ FinImplies Eq117 Eq332 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_82 : ¬ FinImplies Eq117 Eq334 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_83 : ¬ FinImplies Eq117 Eq335 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_84 : FinImplies Eq117 Eq358 := ((atomic_117_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_37_85 : ¬ FinImplies Eq117 Eq359 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_86 : ¬ FinImplies Eq117 Eq360 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_87 : ¬ FinImplies Eq117 Eq361 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_88 : ¬ FinImplies Eq117 Eq362 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_89 : ¬ FinImplies Eq117 Eq363 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_90 : ¬ FinImplies Eq117 Eq364 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_91 : ¬ FinImplies Eq117 Eq365 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_92 : ¬ FinImplies Eq117 Eq366 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_93 : ¬ FinImplies Eq117 Eq367 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_94 : ¬ FinImplies Eq117 Eq369 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_95 : ¬ FinImplies Eq117 Eq370 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_96 : ¬ FinImplies Eq117 Eq371 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_97 : FinImplies Eq117 Eq374 := (atomic_117_2.toFin.trans atomic_2_374.toFin)
theorem q_37_98 : ¬ FinImplies Eq117 Eq377 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_99 : ¬ FinImplies Eq117 Eq378 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_100 : ¬ FinImplies Eq117 Eq380 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_101 : ¬ FinImplies Eq117 Eq383 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_102 : ¬ FinImplies Eq117 Eq384 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_37_103 : ¬ FinImplies Eq117 Eq394 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq117 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_0 : FinImplies Eq123 Eq0 := ((atomic_123_7.toFin.trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_38_1 : ¬ FinImplies Eq123 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_2 : ¬ FinImplies Eq123 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_3 : ¬ FinImplies Eq123 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_4 : ¬ FinImplies Eq123 Eq4 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_5 : FinImplies Eq123 Eq7 := atomic_123_7.toFin
theorem q_38_6 : ¬ FinImplies Eq123 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_7 : ¬ FinImplies Eq123 Eq9 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_8 : ¬ FinImplies Eq123 Eq12 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_9 : ¬ FinImplies Eq123 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_10 : ¬ FinImplies Eq123 Eq15 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_11 : ¬ FinImplies Eq123 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_12 : ¬ FinImplies Eq123 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_13 : ¬ FinImplies Eq123 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_14 : ¬ FinImplies Eq123 Eq27 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_15 : ¬ FinImplies Eq123 Eq30 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_16 : ¬ FinImplies Eq123 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_17 : ¬ FinImplies Eq123 Eq38 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_18 : ¬ FinImplies Eq123 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_19 : ¬ FinImplies Eq123 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_20 : ¬ FinImplies Eq123 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_21 : ¬ FinImplies Eq123 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_22 : ¬ FinImplies Eq123 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_23 : ¬ FinImplies Eq123 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_24 : ¬ FinImplies Eq123 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_25 : ¬ FinImplies Eq123 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_26 : ¬ FinImplies Eq123 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_27 : ¬ FinImplies Eq123 Eq61 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_28 : ¬ FinImplies Eq123 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_29 : ¬ FinImplies Eq123 Eq64 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_30 : ¬ FinImplies Eq123 Eq71 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_31 : ¬ FinImplies Eq123 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_32 : ¬ FinImplies Eq123 Eq74 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_33 : ¬ FinImplies Eq123 Eq100 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_34 : ¬ FinImplies Eq123 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_35 : ¬ FinImplies Eq123 Eq103 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_36 : ¬ FinImplies Eq123 Eq116 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_37 : ¬ FinImplies Eq123 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_38 : FinImplies Eq123 Eq123 := fun _ _ _ h => h
theorem q_38_39 : ¬ FinImplies Eq123 Eq137 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_40 : ¬ FinImplies Eq123 Eq158 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_41 : ¬ FinImplies Eq123 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_42 : ¬ FinImplies Eq123 Eq161 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_43 : ¬ FinImplies Eq123 Eq165 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_44 : ¬ FinImplies Eq123 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_45 : ¬ FinImplies Eq123 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_46 : ¬ FinImplies Eq123 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_47 : ¬ FinImplies Eq123 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_48 : ¬ FinImplies Eq123 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_49 : ¬ FinImplies Eq123 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_50 : ¬ FinImplies Eq123 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_51 : ¬ FinImplies Eq123 Eq217 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_52 : ¬ FinImplies Eq123 Eq220 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_53 : ¬ FinImplies Eq123 Eq223 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_54 : ¬ FinImplies Eq123 Eq227 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_55 : ¬ FinImplies Eq123 Eq230 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_56 : ¬ FinImplies Eq123 Eq237 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_57 : ¬ FinImplies Eq123 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_58 : ¬ FinImplies Eq123 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_59 : ¬ FinImplies Eq123 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_60 : ¬ FinImplies Eq123 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_61 : ¬ FinImplies Eq123 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_62 : ¬ FinImplies Eq123 Eq269 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_63 : ¬ FinImplies Eq123 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_64 : ¬ FinImplies Eq123 Eq272 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_65 : ¬ FinImplies Eq123 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_66 : ¬ FinImplies Eq123 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_67 : ¬ FinImplies Eq123 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_68 : ¬ FinImplies Eq123 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_69 : ¬ FinImplies Eq123 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_70 : ¬ FinImplies Eq123 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_71 : ¬ FinImplies Eq123 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_72 : ¬ FinImplies Eq123 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_73 : ¬ FinImplies Eq123 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_74 : ¬ FinImplies Eq123 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_75 : ¬ FinImplies Eq123 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_76 : ¬ FinImplies Eq123 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_77 : ¬ FinImplies Eq123 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_78 : ¬ FinImplies Eq123 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_79 : ¬ FinImplies Eq123 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_80 : ¬ FinImplies Eq123 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_81 : ¬ FinImplies Eq123 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_82 : ¬ FinImplies Eq123 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_83 : ¬ FinImplies Eq123 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_84 : FinImplies Eq123 Eq358 := (atomic_123_7.toFin.trans atomic_7_358.toFin)
theorem q_38_85 : ¬ FinImplies Eq123 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_86 : ¬ FinImplies Eq123 Eq360 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_87 : ¬ FinImplies Eq123 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_88 : ¬ FinImplies Eq123 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_89 : ¬ FinImplies Eq123 Eq363 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_90 : ¬ FinImplies Eq123 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_91 : ¬ FinImplies Eq123 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_92 : ¬ FinImplies Eq123 Eq366 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_93 : ¬ FinImplies Eq123 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_94 : ¬ FinImplies Eq123 Eq369 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_95 : ¬ FinImplies Eq123 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_38_96 : ¬ FinImplies Eq123 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_97 : FinImplies Eq123 Eq374 := atomic_123_374.toFin
theorem q_38_98 : ¬ FinImplies Eq123 Eq377 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_99 : ¬ FinImplies Eq123 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_100 : ¬ FinImplies Eq123 Eq380 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_101 : ¬ FinImplies Eq123 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_102 : ¬ FinImplies Eq123 Eq384 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_38_103 : ¬ FinImplies Eq123 Eq394 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq123 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_0 : FinImplies Eq137 Eq0 := (((atomic_137_15.toFin.trans atomic_15_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_39_1 : ¬ FinImplies Eq137 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_2 : ¬ FinImplies Eq137 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_3 : ¬ FinImplies Eq137 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_4 : ¬ FinImplies Eq137 Eq4 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_5 : FinImplies Eq137 Eq7 := (atomic_137_15.toFin.trans atomic_15_7.toFin)
theorem q_39_6 : ¬ FinImplies Eq137 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_7 : ¬ FinImplies Eq137 Eq9 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_8 : ¬ FinImplies Eq137 Eq12 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_9 : ¬ FinImplies Eq137 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_10 : FinImplies Eq137 Eq15 := atomic_137_15.toFin
theorem q_39_11 : ¬ FinImplies Eq137 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_12 : ¬ FinImplies Eq137 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_13 : ¬ FinImplies Eq137 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_14 : ¬ FinImplies Eq137 Eq27 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_15 : ¬ FinImplies Eq137 Eq30 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_16 : ¬ FinImplies Eq137 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_17 : ¬ FinImplies Eq137 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_18 : ¬ FinImplies Eq137 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_19 : ¬ FinImplies Eq137 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_20 : ¬ FinImplies Eq137 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_21 : ¬ FinImplies Eq137 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_22 : ¬ FinImplies Eq137 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_23 : ¬ FinImplies Eq137 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_24 : ¬ FinImplies Eq137 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_25 : ¬ FinImplies Eq137 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_26 : ¬ FinImplies Eq137 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_27 : ¬ FinImplies Eq137 Eq61 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_28 : ¬ FinImplies Eq137 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_29 : ¬ FinImplies Eq137 Eq64 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_30 : ¬ FinImplies Eq137 Eq71 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_31 : ¬ FinImplies Eq137 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_32 : ¬ FinImplies Eq137 Eq74 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_33 : ¬ FinImplies Eq137 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_34 : ¬ FinImplies Eq137 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_35 : FinImplies Eq137 Eq103 := (atomic_137_165.toFin.trans atomic_165_103.toFin)
theorem q_39_36 : FinImplies Eq137 Eq116 := atomic_137_116.toFin
theorem q_39_37 : ¬ FinImplies Eq137 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_38 : ¬ FinImplies Eq137 Eq123 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_39 : FinImplies Eq137 Eq137 := fun _ _ _ h => h
theorem q_39_40 : FinImplies Eq137 Eq158 := atomic_137_158.toFin
theorem q_39_41 : ¬ FinImplies Eq137 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_42 : ¬ FinImplies Eq137 Eq161 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_43 : FinImplies Eq137 Eq165 := atomic_137_165.toFin
theorem q_39_44 : ¬ FinImplies Eq137 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_45 : ¬ FinImplies Eq137 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_46 : ¬ FinImplies Eq137 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_47 : ¬ FinImplies Eq137 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_48 : ¬ FinImplies Eq137 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_49 : ¬ FinImplies Eq137 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_50 : ¬ FinImplies Eq137 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_51 : ¬ FinImplies Eq137 Eq217 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_52 : ¬ FinImplies Eq137 Eq220 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_53 : ¬ FinImplies Eq137 Eq223 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_54 : ¬ FinImplies Eq137 Eq227 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_55 : ¬ FinImplies Eq137 Eq230 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_56 : ¬ FinImplies Eq137 Eq237 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_57 : ¬ FinImplies Eq137 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_58 : ¬ FinImplies Eq137 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_59 : ¬ FinImplies Eq137 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_60 : ¬ FinImplies Eq137 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_61 : ¬ FinImplies Eq137 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_62 : ¬ FinImplies Eq137 Eq269 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_63 : ¬ FinImplies Eq137 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_64 : ¬ FinImplies Eq137 Eq272 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_65 : ¬ FinImplies Eq137 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_66 : ¬ FinImplies Eq137 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_67 : ¬ FinImplies Eq137 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_68 : ¬ FinImplies Eq137 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_69 : ¬ FinImplies Eq137 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_70 : ¬ FinImplies Eq137 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_71 : ¬ FinImplies Eq137 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_72 : ¬ FinImplies Eq137 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_73 : ¬ FinImplies Eq137 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_74 : ¬ FinImplies Eq137 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_75 : ¬ FinImplies Eq137 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_76 : ¬ FinImplies Eq137 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_77 : ¬ FinImplies Eq137 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_78 : ¬ FinImplies Eq137 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_79 : ¬ FinImplies Eq137 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_80 : ¬ FinImplies Eq137 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_81 : ¬ FinImplies Eq137 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_82 : ¬ FinImplies Eq137 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_83 : ¬ FinImplies Eq137 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_84 : FinImplies Eq137 Eq358 := ((atomic_137_15.toFin.trans atomic_15_7.toFin).trans atomic_7_358.toFin)
theorem q_39_85 : ¬ FinImplies Eq137 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_86 : ¬ FinImplies Eq137 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_87 : ¬ FinImplies Eq137 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_88 : ¬ FinImplies Eq137 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_89 : FinImplies Eq137 Eq363 := (atomic_137_165.toFin.trans atomic_165_363.toFin)
theorem q_39_90 : ¬ FinImplies Eq137 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_91 : ¬ FinImplies Eq137 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_92 : ¬ FinImplies Eq137 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_93 : ¬ FinImplies Eq137 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_94 : ¬ FinImplies Eq137 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_95 : ¬ FinImplies Eq137 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_96 : ¬ FinImplies Eq137 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_97 : FinImplies Eq137 Eq374 := (atomic_137_15.toFin.trans atomic_15_374.toFin)
theorem q_39_98 : ¬ FinImplies Eq137 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_39_99 : ¬ FinImplies Eq137 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_100 : ¬ FinImplies Eq137 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq137 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_39_101 : ¬ FinImplies Eq137 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq137 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_39_102 : FinImplies Eq137 Eq384 := (atomic_137_165.toFin.trans atomic_165_384.toFin)
theorem q_39_103 : FinImplies Eq137 Eq394 := atomic_137_394.toFin
theorem q_40_0 : FinImplies Eq158 Eq0 := ((atomic_158_7.toFin.trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_40_1 : ¬ FinImplies Eq158 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_2 : ¬ FinImplies Eq158 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_3 : ¬ FinImplies Eq158 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_4 : ¬ FinImplies Eq158 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_5 : FinImplies Eq158 Eq7 := atomic_158_7.toFin
theorem q_40_6 : ¬ FinImplies Eq158 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_7 : ¬ FinImplies Eq158 Eq9 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq158 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_8 : ¬ FinImplies Eq158 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_9 : ¬ FinImplies Eq158 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_10 : ¬ FinImplies Eq158 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_11 : ¬ FinImplies Eq158 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_12 : ¬ FinImplies Eq158 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_13 : ¬ FinImplies Eq158 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_14 : ¬ FinImplies Eq158 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_15 : ¬ FinImplies Eq158 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_16 : ¬ FinImplies Eq158 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_17 : ¬ FinImplies Eq158 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_18 : ¬ FinImplies Eq158 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_19 : ¬ FinImplies Eq158 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_20 : ¬ FinImplies Eq158 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_21 : ¬ FinImplies Eq158 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_22 : ¬ FinImplies Eq158 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_23 : ¬ FinImplies Eq158 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_24 : ¬ FinImplies Eq158 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_25 : ¬ FinImplies Eq158 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_26 : ¬ FinImplies Eq158 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_27 : ¬ FinImplies Eq158 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_28 : ¬ FinImplies Eq158 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_29 : ¬ FinImplies Eq158 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_30 : ¬ FinImplies Eq158 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_31 : ¬ FinImplies Eq158 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_32 : ¬ FinImplies Eq158 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_33 : ¬ FinImplies Eq158 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq158 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_40_34 : ¬ FinImplies Eq158 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_35 : ¬ FinImplies Eq158 Eq103 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq158 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_36 : ¬ FinImplies Eq158 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_37 : ¬ FinImplies Eq158 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_38 : ¬ FinImplies Eq158 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_39 : ¬ FinImplies Eq158 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_40 : FinImplies Eq158 Eq158 := fun _ _ _ h => h
theorem q_40_41 : ¬ FinImplies Eq158 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_42 : ¬ FinImplies Eq158 Eq161 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq158 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_43 : ¬ FinImplies Eq158 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_44 : ¬ FinImplies Eq158 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_45 : ¬ FinImplies Eq158 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_46 : ¬ FinImplies Eq158 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_47 : ¬ FinImplies Eq158 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_48 : ¬ FinImplies Eq158 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_49 : ¬ FinImplies Eq158 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_50 : ¬ FinImplies Eq158 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_51 : ¬ FinImplies Eq158 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_52 : ¬ FinImplies Eq158 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_53 : ¬ FinImplies Eq158 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_54 : ¬ FinImplies Eq158 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_55 : ¬ FinImplies Eq158 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_56 : ¬ FinImplies Eq158 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_57 : ¬ FinImplies Eq158 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_58 : ¬ FinImplies Eq158 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_59 : ¬ FinImplies Eq158 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_60 : ¬ FinImplies Eq158 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_61 : ¬ FinImplies Eq158 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_62 : ¬ FinImplies Eq158 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_63 : ¬ FinImplies Eq158 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_64 : ¬ FinImplies Eq158 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_65 : ¬ FinImplies Eq158 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_66 : ¬ FinImplies Eq158 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_67 : ¬ FinImplies Eq158 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_68 : ¬ FinImplies Eq158 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_69 : ¬ FinImplies Eq158 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_70 : ¬ FinImplies Eq158 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_71 : ¬ FinImplies Eq158 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_72 : ¬ FinImplies Eq158 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_73 : ¬ FinImplies Eq158 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_74 : ¬ FinImplies Eq158 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_75 : ¬ FinImplies Eq158 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_76 : ¬ FinImplies Eq158 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_77 : ¬ FinImplies Eq158 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_78 : ¬ FinImplies Eq158 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_79 : ¬ FinImplies Eq158 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_80 : ¬ FinImplies Eq158 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_81 : ¬ FinImplies Eq158 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_82 : ¬ FinImplies Eq158 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_83 : ¬ FinImplies Eq158 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_84 : FinImplies Eq158 Eq358 := (atomic_158_7.toFin.trans atomic_7_358.toFin)
theorem q_40_85 : ¬ FinImplies Eq158 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_86 : ¬ FinImplies Eq158 Eq360 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq158 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_87 : ¬ FinImplies Eq158 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_88 : ¬ FinImplies Eq158 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_89 : ¬ FinImplies Eq158 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_90 : ¬ FinImplies Eq158 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_91 : ¬ FinImplies Eq158 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_92 : ¬ FinImplies Eq158 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_93 : ¬ FinImplies Eq158 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_94 : ¬ FinImplies Eq158 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_95 : ¬ FinImplies Eq158 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_96 : ¬ FinImplies Eq158 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_97 : FinImplies Eq158 Eq374 := atomic_158_374.toFin
theorem q_40_98 : ¬ FinImplies Eq158 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq158 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_99 : ¬ FinImplies Eq158 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_100 : ¬ FinImplies Eq158 Eq380 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq158 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_40_101 : ¬ FinImplies Eq158 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_102 : ¬ FinImplies Eq158 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_40_103 : ¬ FinImplies Eq158 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq158 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_0 : FinImplies Eq160 Eq0 := (((atomic_160_25.toFin.trans atomic_25_361.toFin).trans atomic_361_306.toFin).trans atomic_306_0.toFin)
theorem q_41_1 : ¬ FinImplies Eq160 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_2 : FinImplies Eq160 Eq2 := (atomic_160_208.toFin.trans atomic_208_2.toFin)
theorem q_41_3 : ¬ FinImplies Eq160 Eq3 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_4 : ¬ FinImplies Eq160 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_5 : FinImplies Eq160 Eq7 := (atomic_160_158.toFin.trans atomic_158_7.toFin)
theorem q_41_6 : FinImplies Eq160 Eq8 := atomic_160_8.toFin
theorem q_41_7 : ¬ FinImplies Eq160 Eq9 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_8 : ¬ FinImplies Eq160 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_9 : ¬ FinImplies Eq160 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_10 : ¬ FinImplies Eq160 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_11 : FinImplies Eq160 Eq22 := ((atomic_160_8.toFin.trans atomic_8_204.toFin).trans atomic_204_22.toFin)
theorem q_41_12 : ¬ FinImplies Eq160 Eq24 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_13 : FinImplies Eq160 Eq25 := atomic_160_25.toFin
theorem q_41_14 : ¬ FinImplies Eq160 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_15 : ¬ FinImplies Eq160 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_16 : ¬ FinImplies Eq160 Eq37 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_17 : ¬ FinImplies Eq160 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_18 : ¬ FinImplies Eq160 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_19 : ¬ FinImplies Eq160 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_20 : ¬ FinImplies Eq160 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_21 : FinImplies Eq160 Eq46 := ((atomic_160_8.toFin.trans atomic_8_48.toFin).trans atomic_48_46.toFin)
theorem q_41_22 : FinImplies Eq160 Eq47 := (atomic_160_8.toFin.trans atomic_8_47.toFin)
theorem q_41_23 : FinImplies Eq160 Eq48 := (atomic_160_8.toFin.trans atomic_8_48.toFin)
theorem q_41_24 : ¬ FinImplies Eq160 Eq51 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_25 : ¬ FinImplies Eq160 Eq52 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_26 : ¬ FinImplies Eq160 Eq54 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_27 : ¬ FinImplies Eq160 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_28 : ¬ FinImplies Eq160 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_29 : ¬ FinImplies Eq160 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_30 : ¬ FinImplies Eq160 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_31 : ¬ FinImplies Eq160 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_32 : ¬ FinImplies Eq160 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_33 : FinImplies Eq160 Eq100 := (atomic_160_8.toFin.trans atomic_8_100.toFin)
theorem q_41_34 : FinImplies Eq160 Eq101 := (atomic_160_8.toFin.trans atomic_8_101.toFin)
theorem q_41_35 : ¬ FinImplies Eq160 Eq103 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_36 : ¬ FinImplies Eq160 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_37 : ¬ FinImplies Eq160 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_38 : ¬ FinImplies Eq160 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_39 : ¬ FinImplies Eq160 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_40 : FinImplies Eq160 Eq158 := atomic_160_158.toFin
theorem q_41_41 : FinImplies Eq160 Eq160 := fun _ _ _ h => h
theorem q_41_42 : ¬ FinImplies Eq160 Eq161 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_43 : ¬ FinImplies Eq160 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_44 : ¬ FinImplies Eq160 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_45 : FinImplies Eq160 Eq202 := (((atomic_160_8.toFin.trans atomic_8_204.toFin).trans atomic_204_22.toFin).trans atomic_22_202.toFin)
theorem q_41_46 : FinImplies Eq160 Eq204 := (atomic_160_8.toFin.trans atomic_8_204.toFin)
theorem q_41_47 : ¬ FinImplies Eq160 Eq205 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_48 : ¬ FinImplies Eq160 Eq207 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_49 : FinImplies Eq160 Eq208 := atomic_160_208.toFin
theorem q_41_50 : ¬ FinImplies Eq160 Eq210 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_51 : ¬ FinImplies Eq160 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_52 : ¬ FinImplies Eq160 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_53 : ¬ FinImplies Eq160 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_54 : ¬ FinImplies Eq160 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_55 : ¬ FinImplies Eq160 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_56 : ¬ FinImplies Eq160 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_57 : ¬ FinImplies Eq160 Eq256 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_58 : ¬ FinImplies Eq160 Eq259 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_59 : FinImplies Eq160 Eq262 := (atomic_160_25.toFin.trans atomic_25_262.toFin)
theorem q_41_60 : ¬ FinImplies Eq160 Eq263 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_61 : ¬ FinImplies Eq160 Eq265 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_62 : ¬ FinImplies Eq160 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_63 : ¬ FinImplies Eq160 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_64 : ¬ FinImplies Eq160 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_65 : FinImplies Eq160 Eq306 := ((atomic_160_25.toFin.trans atomic_25_361.toFin).trans atomic_361_306.toFin)
theorem q_41_66 : FinImplies Eq160 Eq307 := ((atomic_160_8.toFin.trans atomic_8_326.toFin).trans atomic_326_307.toFin)
theorem q_41_67 : ¬ FinImplies Eq160 Eq308 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_68 : ¬ FinImplies Eq160 Eq309 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_69 : ¬ FinImplies Eq160 Eq310 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_70 : ¬ FinImplies Eq160 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_71 : ¬ FinImplies Eq160 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_72 : ¬ FinImplies Eq160 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_73 : ¬ FinImplies Eq160 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_74 : ¬ FinImplies Eq160 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_75 : ¬ FinImplies Eq160 Eq322 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_76 : FinImplies Eq160 Eq324 := ((atomic_160_8.toFin.trans atomic_8_326.toFin).trans atomic_326_324.toFin)
theorem q_41_77 : FinImplies Eq160 Eq325 := ((atomic_160_208.toFin.trans atomic_208_2.toFin).trans atomic_2_325.toFin)
theorem q_41_78 : FinImplies Eq160 Eq326 := (atomic_160_8.toFin.trans atomic_8_326.toFin)
theorem q_41_79 : ¬ FinImplies Eq160 Eq328 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_80 : ¬ FinImplies Eq160 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_81 : ¬ FinImplies Eq160 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_82 : ¬ FinImplies Eq160 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_83 : ¬ FinImplies Eq160 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_84 : FinImplies Eq160 Eq358 := ((atomic_160_25.toFin.trans atomic_25_361.toFin).trans atomic_361_358.toFin)
theorem q_41_85 : ¬ FinImplies Eq160 Eq359 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_86 : ¬ FinImplies Eq160 Eq360 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_87 : FinImplies Eq160 Eq361 := (atomic_160_25.toFin.trans atomic_25_361.toFin)
theorem q_41_88 : ¬ FinImplies Eq160 Eq362 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_89 : ¬ FinImplies Eq160 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_90 : ¬ FinImplies Eq160 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_91 : ¬ FinImplies Eq160 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_92 : ¬ FinImplies Eq160 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_93 : ¬ FinImplies Eq160 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_94 : ¬ FinImplies Eq160 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_95 : ¬ FinImplies Eq160 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_96 : ¬ FinImplies Eq160 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_97 : FinImplies Eq160 Eq374 := (atomic_160_158.toFin.trans atomic_158_374.toFin)
theorem q_41_98 : ¬ FinImplies Eq160 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_99 : ¬ FinImplies Eq160 Eq378 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_100 : ¬ FinImplies Eq160 Eq380 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq160 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_41_101 : ¬ FinImplies Eq160 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_102 : ¬ FinImplies Eq160 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_41_103 : ¬ FinImplies Eq160 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq160 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_35 (cj : Fin 104) : Bool :=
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

def qRowBool_36 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_37 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_38 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_39 (cj : Fin 104) : Bool :=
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
                true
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
                true
              else
                true
            else
              if cj.val < 38 then
                false
              else
                false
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
              false
            else
              if cj.val < 44 then
                true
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

def qRowBool_40 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_41 (cj : Fin 104) : Bool :=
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
              true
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
                true
              else
                true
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
                true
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
                true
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
