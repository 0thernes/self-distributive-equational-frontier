module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 01 (classes 7..13, 728 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_7_0 : FinImplies Eq9 Eq0 := ((atomic_9_360.toFin.trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_7_1 : ¬ FinImplies Eq9 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_2 : ¬ FinImplies Eq9 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_3 : ¬ FinImplies Eq9 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_4 : ¬ FinImplies Eq9 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_5 : FinImplies Eq9 Eq7 := (atomic_9_100.toFin.trans atomic_100_7.toFin)
theorem q_7_6 : ¬ FinImplies Eq9 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_7 : FinImplies Eq9 Eq9 := fun _ _ _ h => h
theorem q_7_8 : ¬ FinImplies Eq9 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_9 : ¬ FinImplies Eq9 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_10 : ¬ FinImplies Eq9 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_11 : ¬ FinImplies Eq9 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_12 : ¬ FinImplies Eq9 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_13 : ¬ FinImplies Eq9 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_14 : ¬ FinImplies Eq9 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_15 : ¬ FinImplies Eq9 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_16 : ¬ FinImplies Eq9 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_17 : ¬ FinImplies Eq9 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_18 : ¬ FinImplies Eq9 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_19 : ¬ FinImplies Eq9 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_20 : ¬ FinImplies Eq9 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_21 : ¬ FinImplies Eq9 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_22 : ¬ FinImplies Eq9 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_23 : ¬ FinImplies Eq9 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_24 : ¬ FinImplies Eq9 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_25 : ¬ FinImplies Eq9 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_26 : ¬ FinImplies Eq9 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_27 : ¬ FinImplies Eq9 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_28 : ¬ FinImplies Eq9 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_29 : ¬ FinImplies Eq9 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_30 : ¬ FinImplies Eq9 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_31 : ¬ FinImplies Eq9 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_32 : ¬ FinImplies Eq9 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_33 : FinImplies Eq9 Eq100 := atomic_9_100.toFin
theorem q_7_34 : ¬ FinImplies Eq9 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_35 : FinImplies Eq9 Eq103 := atomic_9_103.toFin
theorem q_7_36 : ¬ FinImplies Eq9 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_37 : ¬ FinImplies Eq9 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_38 : ¬ FinImplies Eq9 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_39 : ¬ FinImplies Eq9 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_40 : FinImplies Eq9 Eq158 := atomic_9_158.toFin
theorem q_7_41 : ¬ FinImplies Eq9 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_42 : ¬ FinImplies Eq9 Eq161 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq9 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_43 : ¬ FinImplies Eq9 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_44 : ¬ FinImplies Eq9 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_45 : ¬ FinImplies Eq9 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_46 : ¬ FinImplies Eq9 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_47 : ¬ FinImplies Eq9 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_48 : ¬ FinImplies Eq9 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_49 : ¬ FinImplies Eq9 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_50 : ¬ FinImplies Eq9 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_51 : ¬ FinImplies Eq9 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_52 : ¬ FinImplies Eq9 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_53 : ¬ FinImplies Eq9 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_54 : ¬ FinImplies Eq9 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_55 : ¬ FinImplies Eq9 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_56 : ¬ FinImplies Eq9 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_57 : ¬ FinImplies Eq9 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_58 : ¬ FinImplies Eq9 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_59 : ¬ FinImplies Eq9 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_60 : ¬ FinImplies Eq9 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_61 : ¬ FinImplies Eq9 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_62 : ¬ FinImplies Eq9 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_63 : ¬ FinImplies Eq9 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_64 : ¬ FinImplies Eq9 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_65 : ¬ FinImplies Eq9 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_66 : ¬ FinImplies Eq9 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_67 : ¬ FinImplies Eq9 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_68 : ¬ FinImplies Eq9 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_69 : ¬ FinImplies Eq9 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_70 : ¬ FinImplies Eq9 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_71 : ¬ FinImplies Eq9 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_72 : ¬ FinImplies Eq9 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_73 : ¬ FinImplies Eq9 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_74 : ¬ FinImplies Eq9 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_75 : ¬ FinImplies Eq9 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_76 : ¬ FinImplies Eq9 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_77 : ¬ FinImplies Eq9 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_78 : ¬ FinImplies Eq9 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_79 : ¬ FinImplies Eq9 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_80 : ¬ FinImplies Eq9 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_81 : ¬ FinImplies Eq9 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_82 : ¬ FinImplies Eq9 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_83 : ¬ FinImplies Eq9 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_84 : FinImplies Eq9 Eq358 := (atomic_9_360.toFin.trans atomic_360_358.toFin)
theorem q_7_85 : ¬ FinImplies Eq9 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_86 : FinImplies Eq9 Eq360 := atomic_9_360.toFin
theorem q_7_87 : ¬ FinImplies Eq9 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_88 : ¬ FinImplies Eq9 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_89 : ¬ FinImplies Eq9 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_90 : ¬ FinImplies Eq9 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_91 : ¬ FinImplies Eq9 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_92 : ¬ FinImplies Eq9 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_93 : ¬ FinImplies Eq9 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_94 : ¬ FinImplies Eq9 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_95 : ¬ FinImplies Eq9 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_96 : ¬ FinImplies Eq9 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_7_97 : FinImplies Eq9 Eq374 := (atomic_9_158.toFin.trans atomic_158_374.toFin)
theorem q_7_98 : FinImplies Eq9 Eq377 := atomic_9_377.toFin
theorem q_7_99 : ¬ FinImplies Eq9 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_100 : ¬ FinImplies Eq9 Eq380 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_7_101 : ¬ FinImplies Eq9 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_102 : ¬ FinImplies Eq9 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_7_103 : ¬ FinImplies Eq9 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq9 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_0 : FinImplies Eq12 Eq0 := (((atomic_12_123.toFin.trans atomic_123_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_8_1 : ¬ FinImplies Eq12 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_2 : ¬ FinImplies Eq12 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_3 : ¬ FinImplies Eq12 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_4 : ¬ FinImplies Eq12 Eq4 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_5 : FinImplies Eq12 Eq7 := (atomic_12_123.toFin.trans atomic_123_7.toFin)
theorem q_8_6 : ¬ FinImplies Eq12 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_7 : FinImplies Eq12 Eq9 := (atomic_12_161.toFin.trans atomic_161_9.toFin)
theorem q_8_8 : FinImplies Eq12 Eq12 := fun _ _ _ h => h
theorem q_8_9 : ¬ FinImplies Eq12 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_10 : FinImplies Eq12 Eq15 := (atomic_12_137.toFin.trans atomic_137_15.toFin)
theorem q_8_11 : ¬ FinImplies Eq12 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_12 : ¬ FinImplies Eq12 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_13 : ¬ FinImplies Eq12 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_14 : ¬ FinImplies Eq12 Eq27 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_15 : ¬ FinImplies Eq12 Eq30 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_16 : ¬ FinImplies Eq12 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_17 : FinImplies Eq12 Eq38 := atomic_12_38.toFin
theorem q_8_18 : ¬ FinImplies Eq12 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_19 : ¬ FinImplies Eq12 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_20 : ¬ FinImplies Eq12 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_21 : ¬ FinImplies Eq12 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_22 : ¬ FinImplies Eq12 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_23 : ¬ FinImplies Eq12 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_24 : ¬ FinImplies Eq12 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_25 : ¬ FinImplies Eq12 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_26 : ¬ FinImplies Eq12 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_27 : ¬ FinImplies Eq12 Eq61 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_28 : ¬ FinImplies Eq12 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_29 : ¬ FinImplies Eq12 Eq64 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_30 : ¬ FinImplies Eq12 Eq71 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_31 : ¬ FinImplies Eq12 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_32 : ¬ FinImplies Eq12 Eq74 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_33 : FinImplies Eq12 Eq100 := ((atomic_12_161.toFin.trans atomic_161_9.toFin).trans atomic_9_100.toFin)
theorem q_8_34 : ¬ FinImplies Eq12 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_35 : FinImplies Eq12 Eq103 := ((atomic_12_137.toFin.trans atomic_137_165.toFin).trans atomic_165_103.toFin)
theorem q_8_36 : FinImplies Eq12 Eq116 := (atomic_12_137.toFin.trans atomic_137_116.toFin)
theorem q_8_37 : ¬ FinImplies Eq12 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_38 : FinImplies Eq12 Eq123 := atomic_12_123.toFin
theorem q_8_39 : FinImplies Eq12 Eq137 := atomic_12_137.toFin
theorem q_8_40 : FinImplies Eq12 Eq158 := (atomic_12_137.toFin.trans atomic_137_158.toFin)
theorem q_8_41 : ¬ FinImplies Eq12 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_42 : FinImplies Eq12 Eq161 := atomic_12_161.toFin
theorem q_8_43 : FinImplies Eq12 Eq165 := (atomic_12_137.toFin.trans atomic_137_165.toFin)
theorem q_8_44 : ¬ FinImplies Eq12 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_45 : ¬ FinImplies Eq12 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_46 : ¬ FinImplies Eq12 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_47 : ¬ FinImplies Eq12 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_48 : ¬ FinImplies Eq12 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_49 : ¬ FinImplies Eq12 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_50 : ¬ FinImplies Eq12 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_51 : ¬ FinImplies Eq12 Eq217 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_52 : ¬ FinImplies Eq12 Eq220 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_53 : ¬ FinImplies Eq12 Eq223 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_54 : ¬ FinImplies Eq12 Eq227 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_55 : ¬ FinImplies Eq12 Eq230 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_56 : ¬ FinImplies Eq12 Eq237 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_57 : ¬ FinImplies Eq12 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_58 : ¬ FinImplies Eq12 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_59 : ¬ FinImplies Eq12 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_60 : ¬ FinImplies Eq12 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_61 : ¬ FinImplies Eq12 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_62 : ¬ FinImplies Eq12 Eq269 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_63 : ¬ FinImplies Eq12 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_64 : ¬ FinImplies Eq12 Eq272 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_65 : ¬ FinImplies Eq12 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_66 : ¬ FinImplies Eq12 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_67 : ¬ FinImplies Eq12 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_68 : ¬ FinImplies Eq12 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_69 : ¬ FinImplies Eq12 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_70 : ¬ FinImplies Eq12 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_71 : ¬ FinImplies Eq12 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_72 : ¬ FinImplies Eq12 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_73 : ¬ FinImplies Eq12 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_74 : ¬ FinImplies Eq12 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_75 : ¬ FinImplies Eq12 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_76 : ¬ FinImplies Eq12 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_77 : ¬ FinImplies Eq12 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_78 : ¬ FinImplies Eq12 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_79 : ¬ FinImplies Eq12 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_80 : ¬ FinImplies Eq12 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_81 : ¬ FinImplies Eq12 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_82 : ¬ FinImplies Eq12 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_83 : ¬ FinImplies Eq12 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_84 : FinImplies Eq12 Eq358 := ((atomic_12_123.toFin.trans atomic_123_7.toFin).trans atomic_7_358.toFin)
theorem q_8_85 : ¬ FinImplies Eq12 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_86 : FinImplies Eq12 Eq360 := ((atomic_12_38.toFin.trans atomic_38_369.toFin).trans atomic_369_360.toFin)
theorem q_8_87 : ¬ FinImplies Eq12 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_88 : ¬ FinImplies Eq12 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_89 : FinImplies Eq12 Eq363 := ((atomic_12_38.toFin.trans atomic_38_369.toFin).trans atomic_369_363.toFin)
theorem q_8_90 : ¬ FinImplies Eq12 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_91 : ¬ FinImplies Eq12 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_92 : FinImplies Eq12 Eq366 := ((atomic_12_38.toFin.trans atomic_38_369.toFin).trans atomic_369_366.toFin)
theorem q_8_93 : ¬ FinImplies Eq12 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_94 : FinImplies Eq12 Eq369 := (atomic_12_38.toFin.trans atomic_38_369.toFin)
theorem q_8_95 : ¬ FinImplies Eq12 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_8_96 : ¬ FinImplies Eq12 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_97 : FinImplies Eq12 Eq374 := (atomic_12_123.toFin.trans atomic_123_374.toFin)
theorem q_8_98 : FinImplies Eq12 Eq377 := ((atomic_12_38.toFin.trans atomic_38_380.toFin).trans atomic_380_377.toFin)
theorem q_8_99 : ¬ FinImplies Eq12 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_100 : FinImplies Eq12 Eq380 := (atomic_12_38.toFin.trans atomic_38_380.toFin)
theorem q_8_101 : ¬ FinImplies Eq12 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq12 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_8_102 : FinImplies Eq12 Eq384 := ((atomic_12_38.toFin.trans atomic_38_394.toFin).trans atomic_394_384.toFin)
theorem q_8_103 : FinImplies Eq12 Eq394 := (atomic_12_38.toFin.trans atomic_38_394.toFin)
theorem q_9_0 : FinImplies Eq13 Eq0 := ((atomic_13_364.toFin.trans atomic_364_358.toFin).trans atomic_358_0.toFin)
theorem q_9_1 : ¬ FinImplies Eq13 Eq1 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_2 : FinImplies Eq13 Eq2 := (atomic_13_52.toFin.trans atomic_52_2.toFin)
theorem q_9_3 : ¬ FinImplies Eq13 Eq3 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_4 : ¬ FinImplies Eq13 Eq4 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_5 : FinImplies Eq13 Eq7 := ((atomic_13_52.toFin.trans atomic_52_2.toFin).trans atomic_2_7.toFin)
theorem q_9_6 : ¬ FinImplies Eq13 Eq8 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_7 : ¬ FinImplies Eq13 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_8 : ¬ FinImplies Eq13 Eq12 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_9 : FinImplies Eq13 Eq13 := fun _ _ _ h => h
theorem q_9_10 : ¬ FinImplies Eq13 Eq15 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_11 : FinImplies Eq13 Eq22 := ((atomic_13_52.toFin.trans atomic_52_2.toFin).trans atomic_2_22.toFin)
theorem q_9_12 : ¬ FinImplies Eq13 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_13 : ¬ FinImplies Eq13 Eq25 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_14 : ¬ FinImplies Eq13 Eq27 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_15 : ¬ FinImplies Eq13 Eq30 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_16 : ¬ FinImplies Eq13 Eq37 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_17 : ¬ FinImplies Eq13 Eq38 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_18 : ¬ FinImplies Eq13 Eq39 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_19 : ¬ FinImplies Eq13 Eq40 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_20 : ¬ FinImplies Eq13 Eq42 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_21 : FinImplies Eq13 Eq46 := ((atomic_13_52.toFin.trans atomic_52_2.toFin).trans atomic_2_46.toFin)
theorem q_9_22 : ¬ FinImplies Eq13 Eq47 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_23 : ¬ FinImplies Eq13 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_24 : ¬ FinImplies Eq13 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_25 : FinImplies Eq13 Eq52 := atomic_13_52.toFin
theorem q_9_26 : ¬ FinImplies Eq13 Eq54 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_27 : ¬ FinImplies Eq13 Eq61 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_28 : ¬ FinImplies Eq13 Eq62 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_29 : ¬ FinImplies Eq13 Eq64 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_30 : ¬ FinImplies Eq13 Eq71 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_31 : ¬ FinImplies Eq13 Eq72 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_32 : ¬ FinImplies Eq13 Eq74 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_33 : ¬ FinImplies Eq13 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_34 : ¬ FinImplies Eq13 Eq101 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_35 : ¬ FinImplies Eq13 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_36 : ¬ FinImplies Eq13 Eq116 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_37 : ¬ FinImplies Eq13 Eq117 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_38 : ¬ FinImplies Eq13 Eq123 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_39 : ¬ FinImplies Eq13 Eq137 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_40 : ¬ FinImplies Eq13 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_41 : ¬ FinImplies Eq13 Eq160 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_42 : ¬ FinImplies Eq13 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_43 : ¬ FinImplies Eq13 Eq165 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_44 : ¬ FinImplies Eq13 Eq166 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_45 : FinImplies Eq13 Eq202 := (((atomic_13_52.toFin.trans atomic_52_2.toFin).trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_9_46 : ¬ FinImplies Eq13 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_47 : ¬ FinImplies Eq13 Eq205 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_48 : ¬ FinImplies Eq13 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_49 : ¬ FinImplies Eq13 Eq208 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_50 : ¬ FinImplies Eq13 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_51 : ¬ FinImplies Eq13 Eq217 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_52 : FinImplies Eq13 Eq220 := (atomic_13_272.toFin.trans atomic_272_220.toFin)
theorem q_9_53 : ¬ FinImplies Eq13 Eq223 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_54 : ¬ FinImplies Eq13 Eq227 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_55 : ¬ FinImplies Eq13 Eq230 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_56 : ¬ FinImplies Eq13 Eq237 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_57 : ¬ FinImplies Eq13 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_58 : ¬ FinImplies Eq13 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_59 : ¬ FinImplies Eq13 Eq262 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_60 : ¬ FinImplies Eq13 Eq263 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_61 : ¬ FinImplies Eq13 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_62 : ¬ FinImplies Eq13 Eq269 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_63 : ¬ FinImplies Eq13 Eq270 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_64 : FinImplies Eq13 Eq272 := atomic_13_272.toFin
theorem q_9_65 : FinImplies Eq13 Eq306 := ((atomic_13_364.toFin.trans atomic_364_312.toFin).trans atomic_312_306.toFin)
theorem q_9_66 : ¬ FinImplies Eq13 Eq307 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_67 : ¬ FinImplies Eq13 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_68 : ¬ FinImplies Eq13 Eq309 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_69 : ¬ FinImplies Eq13 Eq310 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_70 : ¬ FinImplies Eq13 Eq311 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_71 : FinImplies Eq13 Eq312 := (atomic_13_364.toFin.trans atomic_364_312.toFin)
theorem q_9_72 : ¬ FinImplies Eq13 Eq313 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_73 : ¬ FinImplies Eq13 Eq314 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_74 : ¬ FinImplies Eq13 Eq317 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_75 : ¬ FinImplies Eq13 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_76 : ¬ FinImplies Eq13 Eq324 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_77 : FinImplies Eq13 Eq325 := ((atomic_13_52.toFin.trans atomic_52_2.toFin).trans atomic_2_325.toFin)
theorem q_9_78 : ¬ FinImplies Eq13 Eq326 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_79 : ¬ FinImplies Eq13 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_80 : ¬ FinImplies Eq13 Eq331 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_81 : ¬ FinImplies Eq13 Eq332 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_82 : ¬ FinImplies Eq13 Eq334 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_83 : ¬ FinImplies Eq13 Eq335 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_84 : FinImplies Eq13 Eq358 := (atomic_13_364.toFin.trans atomic_364_358.toFin)
theorem q_9_85 : ¬ FinImplies Eq13 Eq359 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_86 : ¬ FinImplies Eq13 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_87 : ¬ FinImplies Eq13 Eq361 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_88 : ¬ FinImplies Eq13 Eq362 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_89 : ¬ FinImplies Eq13 Eq363 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_90 : FinImplies Eq13 Eq364 := atomic_13_364.toFin
theorem q_9_91 : ¬ FinImplies Eq13 Eq365 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_92 : ¬ FinImplies Eq13 Eq366 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_93 : ¬ FinImplies Eq13 Eq367 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_94 : ¬ FinImplies Eq13 Eq369 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_95 : ¬ FinImplies Eq13 Eq370 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_96 : ¬ FinImplies Eq13 Eq371 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_9_97 : FinImplies Eq13 Eq374 := ((atomic_13_52.toFin.trans atomic_52_2.toFin).trans atomic_2_374.toFin)
theorem q_9_98 : ¬ FinImplies Eq13 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_99 : ¬ FinImplies Eq13 Eq378 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_100 : ¬ FinImplies Eq13 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_101 : ¬ FinImplies Eq13 Eq383 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_102 : ¬ FinImplies Eq13 Eq384 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_9_103 : ¬ FinImplies Eq13 Eq394 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq13 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_0 : FinImplies Eq15 Eq0 := ((atomic_15_7.toFin.trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_10_1 : ¬ FinImplies Eq15 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_2 : ¬ FinImplies Eq15 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_3 : ¬ FinImplies Eq15 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_4 : ¬ FinImplies Eq15 Eq4 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_5 : FinImplies Eq15 Eq7 := atomic_15_7.toFin
theorem q_10_6 : ¬ FinImplies Eq15 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_7 : ¬ FinImplies Eq15 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_8 : ¬ FinImplies Eq15 Eq12 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_9 : ¬ FinImplies Eq15 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_10 : FinImplies Eq15 Eq15 := fun _ _ _ h => h
theorem q_10_11 : ¬ FinImplies Eq15 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_12 : ¬ FinImplies Eq15 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_13 : ¬ FinImplies Eq15 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_14 : ¬ FinImplies Eq15 Eq27 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_15 : ¬ FinImplies Eq15 Eq30 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_16 : ¬ FinImplies Eq15 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_17 : ¬ FinImplies Eq15 Eq38 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_18 : ¬ FinImplies Eq15 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_19 : ¬ FinImplies Eq15 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_20 : ¬ FinImplies Eq15 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_21 : ¬ FinImplies Eq15 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_22 : ¬ FinImplies Eq15 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_23 : ¬ FinImplies Eq15 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_24 : ¬ FinImplies Eq15 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_25 : ¬ FinImplies Eq15 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_26 : ¬ FinImplies Eq15 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_27 : ¬ FinImplies Eq15 Eq61 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_28 : ¬ FinImplies Eq15 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_29 : ¬ FinImplies Eq15 Eq64 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_30 : ¬ FinImplies Eq15 Eq71 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_31 : ¬ FinImplies Eq15 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_32 : ¬ FinImplies Eq15 Eq74 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_33 : ¬ FinImplies Eq15 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_34 : ¬ FinImplies Eq15 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_35 : ¬ FinImplies Eq15 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_36 : ¬ FinImplies Eq15 Eq116 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_37 : ¬ FinImplies Eq15 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_38 : ¬ FinImplies Eq15 Eq123 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_39 : ¬ FinImplies Eq15 Eq137 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_40 : ¬ FinImplies Eq15 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_41 : ¬ FinImplies Eq15 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_42 : ¬ FinImplies Eq15 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_43 : ¬ FinImplies Eq15 Eq165 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_44 : ¬ FinImplies Eq15 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_45 : ¬ FinImplies Eq15 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_46 : ¬ FinImplies Eq15 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_47 : ¬ FinImplies Eq15 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_48 : ¬ FinImplies Eq15 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_49 : ¬ FinImplies Eq15 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_50 : ¬ FinImplies Eq15 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_51 : ¬ FinImplies Eq15 Eq217 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_52 : ¬ FinImplies Eq15 Eq220 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_53 : ¬ FinImplies Eq15 Eq223 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_54 : ¬ FinImplies Eq15 Eq227 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_55 : ¬ FinImplies Eq15 Eq230 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_56 : ¬ FinImplies Eq15 Eq237 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_57 : ¬ FinImplies Eq15 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_58 : ¬ FinImplies Eq15 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_59 : ¬ FinImplies Eq15 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_60 : ¬ FinImplies Eq15 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_61 : ¬ FinImplies Eq15 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_62 : ¬ FinImplies Eq15 Eq269 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_63 : ¬ FinImplies Eq15 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_64 : ¬ FinImplies Eq15 Eq272 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_65 : ¬ FinImplies Eq15 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_66 : ¬ FinImplies Eq15 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_67 : ¬ FinImplies Eq15 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_68 : ¬ FinImplies Eq15 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_69 : ¬ FinImplies Eq15 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_70 : ¬ FinImplies Eq15 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_71 : ¬ FinImplies Eq15 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_72 : ¬ FinImplies Eq15 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_73 : ¬ FinImplies Eq15 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_74 : ¬ FinImplies Eq15 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_75 : ¬ FinImplies Eq15 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_76 : ¬ FinImplies Eq15 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_77 : ¬ FinImplies Eq15 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_78 : ¬ FinImplies Eq15 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_79 : ¬ FinImplies Eq15 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_80 : ¬ FinImplies Eq15 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_81 : ¬ FinImplies Eq15 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_82 : ¬ FinImplies Eq15 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_83 : ¬ FinImplies Eq15 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_84 : FinImplies Eq15 Eq358 := (atomic_15_7.toFin.trans atomic_7_358.toFin)
theorem q_10_85 : ¬ FinImplies Eq15 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_86 : ¬ FinImplies Eq15 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_87 : ¬ FinImplies Eq15 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_88 : ¬ FinImplies Eq15 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_89 : ¬ FinImplies Eq15 Eq363 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_90 : ¬ FinImplies Eq15 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_91 : ¬ FinImplies Eq15 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_92 : ¬ FinImplies Eq15 Eq366 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_93 : ¬ FinImplies Eq15 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_94 : ¬ FinImplies Eq15 Eq369 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_95 : ¬ FinImplies Eq15 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_10_96 : ¬ FinImplies Eq15 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_97 : FinImplies Eq15 Eq374 := atomic_15_374.toFin
theorem q_10_98 : ¬ FinImplies Eq15 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_99 : ¬ FinImplies Eq15 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_100 : ¬ FinImplies Eq15 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_101 : ¬ FinImplies Eq15 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_102 : ¬ FinImplies Eq15 Eq384 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_10_103 : ¬ FinImplies Eq15 Eq394 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq15 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_0 : FinImplies Eq22 Eq0 := (atomic_22_202.toFin.trans atomic_202_0.toFin)
theorem q_11_1 : ¬ FinImplies Eq22 Eq1 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_2 : ¬ FinImplies Eq22 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq22 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_3 : ¬ FinImplies Eq22 Eq3 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_4 : ¬ FinImplies Eq22 Eq4 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_5 : ¬ FinImplies Eq22 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq22 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_6 : ¬ FinImplies Eq22 Eq8 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_7 : ¬ FinImplies Eq22 Eq9 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_8 : ¬ FinImplies Eq22 Eq12 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_9 : ¬ FinImplies Eq22 Eq13 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_10 : ¬ FinImplies Eq22 Eq15 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_11 : FinImplies Eq22 Eq22 := fun _ _ _ h => h
theorem q_11_12 : ¬ FinImplies Eq22 Eq24 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_13 : ¬ FinImplies Eq22 Eq25 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_14 : ¬ FinImplies Eq22 Eq27 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_15 : ¬ FinImplies Eq22 Eq30 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_16 : ¬ FinImplies Eq22 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_17 : ¬ FinImplies Eq22 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_18 : ¬ FinImplies Eq22 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_19 : ¬ FinImplies Eq22 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_20 : ¬ FinImplies Eq22 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_21 : ¬ FinImplies Eq22 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq22 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_22 : ¬ FinImplies Eq22 Eq47 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_23 : ¬ FinImplies Eq22 Eq48 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_24 : ¬ FinImplies Eq22 Eq51 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_25 : ¬ FinImplies Eq22 Eq52 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_26 : ¬ FinImplies Eq22 Eq54 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_27 : ¬ FinImplies Eq22 Eq61 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_28 : ¬ FinImplies Eq22 Eq62 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_29 : ¬ FinImplies Eq22 Eq64 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_30 : ¬ FinImplies Eq22 Eq71 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_31 : ¬ FinImplies Eq22 Eq72 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_32 : ¬ FinImplies Eq22 Eq74 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_33 : ¬ FinImplies Eq22 Eq100 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_34 : ¬ FinImplies Eq22 Eq101 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_35 : ¬ FinImplies Eq22 Eq103 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_36 : ¬ FinImplies Eq22 Eq116 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_37 : ¬ FinImplies Eq22 Eq117 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_38 : ¬ FinImplies Eq22 Eq123 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_39 : ¬ FinImplies Eq22 Eq137 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_40 : ¬ FinImplies Eq22 Eq158 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_41 : ¬ FinImplies Eq22 Eq160 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_42 : ¬ FinImplies Eq22 Eq161 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_43 : ¬ FinImplies Eq22 Eq165 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_44 : ¬ FinImplies Eq22 Eq166 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_45 : FinImplies Eq22 Eq202 := atomic_22_202.toFin
theorem q_11_46 : ¬ FinImplies Eq22 Eq204 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_47 : ¬ FinImplies Eq22 Eq205 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_48 : ¬ FinImplies Eq22 Eq207 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_49 : ¬ FinImplies Eq22 Eq208 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_50 : ¬ FinImplies Eq22 Eq210 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_51 : ¬ FinImplies Eq22 Eq217 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_52 : ¬ FinImplies Eq22 Eq220 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_53 : ¬ FinImplies Eq22 Eq223 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_54 : ¬ FinImplies Eq22 Eq227 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_55 : ¬ FinImplies Eq22 Eq230 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_56 : ¬ FinImplies Eq22 Eq237 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_57 : ¬ FinImplies Eq22 Eq256 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_58 : ¬ FinImplies Eq22 Eq259 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_59 : ¬ FinImplies Eq22 Eq262 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_60 : ¬ FinImplies Eq22 Eq263 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_61 : ¬ FinImplies Eq22 Eq265 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_62 : ¬ FinImplies Eq22 Eq269 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_63 : ¬ FinImplies Eq22 Eq270 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_64 : ¬ FinImplies Eq22 Eq272 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_65 : FinImplies Eq22 Eq306 := atomic_22_306.toFin
theorem q_11_66 : ¬ FinImplies Eq22 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_67 : ¬ FinImplies Eq22 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_68 : ¬ FinImplies Eq22 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_69 : ¬ FinImplies Eq22 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_70 : ¬ FinImplies Eq22 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_71 : ¬ FinImplies Eq22 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_72 : ¬ FinImplies Eq22 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_73 : ¬ FinImplies Eq22 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_74 : ¬ FinImplies Eq22 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_75 : ¬ FinImplies Eq22 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_76 : ¬ FinImplies Eq22 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_77 : ¬ FinImplies Eq22 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_78 : ¬ FinImplies Eq22 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_79 : ¬ FinImplies Eq22 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_80 : ¬ FinImplies Eq22 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_81 : ¬ FinImplies Eq22 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_82 : ¬ FinImplies Eq22 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_83 : ¬ FinImplies Eq22 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_84 : ¬ FinImplies Eq22 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq22 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_85 : ¬ FinImplies Eq22 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_86 : ¬ FinImplies Eq22 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_87 : ¬ FinImplies Eq22 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_88 : ¬ FinImplies Eq22 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_89 : ¬ FinImplies Eq22 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_90 : ¬ FinImplies Eq22 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_91 : ¬ FinImplies Eq22 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_92 : ¬ FinImplies Eq22 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_93 : ¬ FinImplies Eq22 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_94 : ¬ FinImplies Eq22 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_95 : ¬ FinImplies Eq22 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_96 : ¬ FinImplies Eq22 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_97 : ¬ FinImplies Eq22 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq22 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_98 : ¬ FinImplies Eq22 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_99 : ¬ FinImplies Eq22 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_100 : ¬ FinImplies Eq22 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_11_101 : ¬ FinImplies Eq22 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_102 : ¬ FinImplies Eq22 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq22 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_11_103 : ¬ FinImplies Eq22 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq22 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_0 : FinImplies Eq24 Eq0 := ((atomic_24_210.toFin.trans atomic_210_202.toFin).trans atomic_202_0.toFin)
theorem q_12_1 : ¬ FinImplies Eq24 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_2 : ¬ FinImplies Eq24 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_3 : ¬ FinImplies Eq24 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_4 : ¬ FinImplies Eq24 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_5 : ¬ FinImplies Eq24 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_6 : ¬ FinImplies Eq24 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_7 : ¬ FinImplies Eq24 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_8 : ¬ FinImplies Eq24 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_9 : ¬ FinImplies Eq24 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_10 : ¬ FinImplies Eq24 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_11 : FinImplies Eq24 Eq22 := (atomic_24_204.toFin.trans atomic_204_22.toFin)
theorem q_12_12 : FinImplies Eq24 Eq24 := fun _ _ _ h => h
theorem q_12_13 : ¬ FinImplies Eq24 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_14 : ¬ FinImplies Eq24 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_15 : ¬ FinImplies Eq24 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_16 : ¬ FinImplies Eq24 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_17 : ¬ FinImplies Eq24 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_18 : ¬ FinImplies Eq24 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_19 : ¬ FinImplies Eq24 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_20 : ¬ FinImplies Eq24 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_21 : ¬ FinImplies Eq24 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_22 : ¬ FinImplies Eq24 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_23 : ¬ FinImplies Eq24 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_24 : ¬ FinImplies Eq24 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_25 : ¬ FinImplies Eq24 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_26 : ¬ FinImplies Eq24 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_27 : ¬ FinImplies Eq24 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_28 : ¬ FinImplies Eq24 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_29 : ¬ FinImplies Eq24 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_30 : ¬ FinImplies Eq24 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_31 : ¬ FinImplies Eq24 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_32 : ¬ FinImplies Eq24 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_33 : ¬ FinImplies Eq24 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_34 : ¬ FinImplies Eq24 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_35 : ¬ FinImplies Eq24 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_36 : ¬ FinImplies Eq24 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_37 : ¬ FinImplies Eq24 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_38 : ¬ FinImplies Eq24 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_39 : ¬ FinImplies Eq24 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_40 : ¬ FinImplies Eq24 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_41 : ¬ FinImplies Eq24 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_42 : ¬ FinImplies Eq24 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_43 : ¬ FinImplies Eq24 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_44 : ¬ FinImplies Eq24 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_45 : FinImplies Eq24 Eq202 := (atomic_24_210.toFin.trans atomic_210_202.toFin)
theorem q_12_46 : FinImplies Eq24 Eq204 := atomic_24_204.toFin
theorem q_12_47 : ¬ FinImplies Eq24 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_48 : FinImplies Eq24 Eq207 := atomic_24_207.toFin
theorem q_12_49 : ¬ FinImplies Eq24 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_50 : FinImplies Eq24 Eq210 := atomic_24_210.toFin
theorem q_12_51 : ¬ FinImplies Eq24 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_52 : ¬ FinImplies Eq24 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_53 : ¬ FinImplies Eq24 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_54 : ¬ FinImplies Eq24 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_55 : ¬ FinImplies Eq24 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_56 : ¬ FinImplies Eq24 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_57 : ¬ FinImplies Eq24 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_58 : ¬ FinImplies Eq24 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_59 : ¬ FinImplies Eq24 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_60 : ¬ FinImplies Eq24 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_61 : ¬ FinImplies Eq24 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_62 : ¬ FinImplies Eq24 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_63 : ¬ FinImplies Eq24 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_64 : ¬ FinImplies Eq24 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_65 : FinImplies Eq24 Eq306 := (atomic_24_308.toFin.trans atomic_308_306.toFin)
theorem q_12_66 : ¬ FinImplies Eq24 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_67 : FinImplies Eq24 Eq308 := atomic_24_308.toFin
theorem q_12_68 : ¬ FinImplies Eq24 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_69 : ¬ FinImplies Eq24 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_70 : ¬ FinImplies Eq24 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_71 : ¬ FinImplies Eq24 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_72 : ¬ FinImplies Eq24 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_73 : ¬ FinImplies Eq24 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_74 : ¬ FinImplies Eq24 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_75 : FinImplies Eq24 Eq322 := atomic_24_322.toFin
theorem q_12_76 : ¬ FinImplies Eq24 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_77 : ¬ FinImplies Eq24 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_78 : ¬ FinImplies Eq24 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_79 : ¬ FinImplies Eq24 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_80 : ¬ FinImplies Eq24 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_81 : ¬ FinImplies Eq24 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_82 : ¬ FinImplies Eq24 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_83 : ¬ FinImplies Eq24 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_84 : ¬ FinImplies Eq24 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_85 : ¬ FinImplies Eq24 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_86 : ¬ FinImplies Eq24 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_87 : ¬ FinImplies Eq24 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_88 : ¬ FinImplies Eq24 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_89 : ¬ FinImplies Eq24 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_90 : ¬ FinImplies Eq24 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_91 : ¬ FinImplies Eq24 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_92 : ¬ FinImplies Eq24 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_93 : ¬ FinImplies Eq24 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_94 : ¬ FinImplies Eq24 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_95 : ¬ FinImplies Eq24 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_96 : ¬ FinImplies Eq24 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_12_97 : ¬ FinImplies Eq24 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_98 : ¬ FinImplies Eq24 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_99 : ¬ FinImplies Eq24 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_100 : ¬ FinImplies Eq24 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_101 : ¬ FinImplies Eq24 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_102 : ¬ FinImplies Eq24 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_12_103 : ¬ FinImplies Eq24 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq24 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_0 : FinImplies Eq25 Eq0 := ((atomic_25_361.toFin.trans atomic_361_306.toFin).trans atomic_306_0.toFin)
theorem q_13_1 : ¬ FinImplies Eq25 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_2 : FinImplies Eq25 Eq2 := (atomic_25_101.toFin.trans atomic_101_2.toFin)
theorem q_13_3 : ¬ FinImplies Eq25 Eq3 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_4 : ¬ FinImplies Eq25 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_5 : FinImplies Eq25 Eq7 := ((atomic_25_101.toFin.trans atomic_101_2.toFin).trans atomic_2_7.toFin)
theorem q_13_6 : ¬ FinImplies Eq25 Eq8 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_7 : ¬ FinImplies Eq25 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_8 : ¬ FinImplies Eq25 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_9 : ¬ FinImplies Eq25 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_10 : ¬ FinImplies Eq25 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_11 : FinImplies Eq25 Eq22 := ((atomic_25_101.toFin.trans atomic_101_2.toFin).trans atomic_2_22.toFin)
theorem q_13_12 : ¬ FinImplies Eq25 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_13 : FinImplies Eq25 Eq25 := fun _ _ _ h => h
theorem q_13_14 : ¬ FinImplies Eq25 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_15 : ¬ FinImplies Eq25 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_16 : ¬ FinImplies Eq25 Eq37 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_17 : ¬ FinImplies Eq25 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_18 : ¬ FinImplies Eq25 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_19 : ¬ FinImplies Eq25 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_20 : ¬ FinImplies Eq25 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_21 : FinImplies Eq25 Eq46 := ((atomic_25_101.toFin.trans atomic_101_2.toFin).trans atomic_2_46.toFin)
theorem q_13_22 : ¬ FinImplies Eq25 Eq47 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_23 : ¬ FinImplies Eq25 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_24 : ¬ FinImplies Eq25 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_25 : ¬ FinImplies Eq25 Eq52 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq25 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_26 : ¬ FinImplies Eq25 Eq54 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq25 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_27 : ¬ FinImplies Eq25 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_28 : ¬ FinImplies Eq25 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_29 : ¬ FinImplies Eq25 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_30 : ¬ FinImplies Eq25 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_31 : ¬ FinImplies Eq25 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_32 : ¬ FinImplies Eq25 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_33 : ¬ FinImplies Eq25 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_34 : FinImplies Eq25 Eq101 := atomic_25_101.toFin
theorem q_13_35 : ¬ FinImplies Eq25 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_36 : ¬ FinImplies Eq25 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_37 : ¬ FinImplies Eq25 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_38 : ¬ FinImplies Eq25 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_39 : ¬ FinImplies Eq25 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_40 : ¬ FinImplies Eq25 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_41 : ¬ FinImplies Eq25 Eq160 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_42 : ¬ FinImplies Eq25 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_43 : ¬ FinImplies Eq25 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_44 : ¬ FinImplies Eq25 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_45 : FinImplies Eq25 Eq202 := (((atomic_25_101.toFin.trans atomic_101_2.toFin).trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_13_46 : ¬ FinImplies Eq25 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_47 : ¬ FinImplies Eq25 Eq205 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_48 : ¬ FinImplies Eq25 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_49 : ¬ FinImplies Eq25 Eq208 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_50 : ¬ FinImplies Eq25 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_51 : ¬ FinImplies Eq25 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_52 : ¬ FinImplies Eq25 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_53 : ¬ FinImplies Eq25 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_54 : ¬ FinImplies Eq25 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_55 : ¬ FinImplies Eq25 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_56 : ¬ FinImplies Eq25 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_57 : ¬ FinImplies Eq25 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_58 : ¬ FinImplies Eq25 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_59 : FinImplies Eq25 Eq262 := atomic_25_262.toFin
theorem q_13_60 : ¬ FinImplies Eq25 Eq263 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_61 : ¬ FinImplies Eq25 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_62 : ¬ FinImplies Eq25 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_63 : ¬ FinImplies Eq25 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_64 : ¬ FinImplies Eq25 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_65 : FinImplies Eq25 Eq306 := (atomic_25_361.toFin.trans atomic_361_306.toFin)
theorem q_13_66 : ¬ FinImplies Eq25 Eq307 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_67 : ¬ FinImplies Eq25 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_68 : ¬ FinImplies Eq25 Eq309 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_69 : ¬ FinImplies Eq25 Eq310 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_70 : ¬ FinImplies Eq25 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_71 : ¬ FinImplies Eq25 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_72 : ¬ FinImplies Eq25 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_73 : ¬ FinImplies Eq25 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_74 : ¬ FinImplies Eq25 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_75 : ¬ FinImplies Eq25 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_76 : ¬ FinImplies Eq25 Eq324 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_77 : FinImplies Eq25 Eq325 := ((atomic_25_101.toFin.trans atomic_101_2.toFin).trans atomic_2_325.toFin)
theorem q_13_78 : ¬ FinImplies Eq25 Eq326 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_79 : ¬ FinImplies Eq25 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_80 : ¬ FinImplies Eq25 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_81 : ¬ FinImplies Eq25 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_82 : ¬ FinImplies Eq25 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_83 : ¬ FinImplies Eq25 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_84 : FinImplies Eq25 Eq358 := (atomic_25_361.toFin.trans atomic_361_358.toFin)
theorem q_13_85 : ¬ FinImplies Eq25 Eq359 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_86 : ¬ FinImplies Eq25 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_87 : FinImplies Eq25 Eq361 := atomic_25_361.toFin
theorem q_13_88 : ¬ FinImplies Eq25 Eq362 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_89 : ¬ FinImplies Eq25 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_90 : ¬ FinImplies Eq25 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_91 : ¬ FinImplies Eq25 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_92 : ¬ FinImplies Eq25 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_93 : ¬ FinImplies Eq25 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_94 : ¬ FinImplies Eq25 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_95 : ¬ FinImplies Eq25 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_96 : ¬ FinImplies Eq25 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_13_97 : FinImplies Eq25 Eq374 := ((atomic_25_101.toFin.trans atomic_101_2.toFin).trans atomic_2_374.toFin)
theorem q_13_98 : ¬ FinImplies Eq25 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_99 : ¬ FinImplies Eq25 Eq378 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_100 : ¬ FinImplies Eq25 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_101 : ¬ FinImplies Eq25 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_102 : ¬ FinImplies Eq25 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_13_103 : ¬ FinImplies Eq25 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq25 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_7 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_8 (cj : Fin 104) : Bool :=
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

def qRowBool_9 (cj : Fin 104) : Bool :=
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
                true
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
              true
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

def qRowBool_10 (cj : Fin 104) : Bool :=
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

def qRowBool_11 (cj : Fin 104) : Bool :=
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

def qRowBool_12 (cj : Fin 104) : Bool :=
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
                true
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
                true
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

def qRowBool_13 (cj : Fin 104) : Bool :=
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
