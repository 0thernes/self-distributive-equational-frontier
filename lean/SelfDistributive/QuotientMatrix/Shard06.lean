module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 06 (classes 42..48, 728 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_42_0 : FinImplies Eq161 Eq0 := (((atomic_161_9.toFin.trans atomic_9_360.toFin).trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_42_1 : ¬ FinImplies Eq161 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_2 : ¬ FinImplies Eq161 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_3 : ¬ FinImplies Eq161 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_4 : ¬ FinImplies Eq161 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_5 : FinImplies Eq161 Eq7 := ((atomic_161_9.toFin.trans atomic_9_100.toFin).trans atomic_100_7.toFin)
theorem q_42_6 : ¬ FinImplies Eq161 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_7 : FinImplies Eq161 Eq9 := atomic_161_9.toFin
theorem q_42_8 : ¬ FinImplies Eq161 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_9 : ¬ FinImplies Eq161 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_10 : ¬ FinImplies Eq161 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_11 : ¬ FinImplies Eq161 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_12 : ¬ FinImplies Eq161 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_13 : ¬ FinImplies Eq161 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_14 : ¬ FinImplies Eq161 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_15 : ¬ FinImplies Eq161 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_16 : ¬ FinImplies Eq161 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_17 : ¬ FinImplies Eq161 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_18 : ¬ FinImplies Eq161 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_19 : ¬ FinImplies Eq161 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_20 : ¬ FinImplies Eq161 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_21 : ¬ FinImplies Eq161 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_22 : ¬ FinImplies Eq161 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_23 : ¬ FinImplies Eq161 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_24 : ¬ FinImplies Eq161 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_25 : ¬ FinImplies Eq161 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_26 : ¬ FinImplies Eq161 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_27 : ¬ FinImplies Eq161 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_28 : ¬ FinImplies Eq161 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_29 : ¬ FinImplies Eq161 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_30 : ¬ FinImplies Eq161 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_31 : ¬ FinImplies Eq161 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_32 : ¬ FinImplies Eq161 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_33 : FinImplies Eq161 Eq100 := (atomic_161_9.toFin.trans atomic_9_100.toFin)
theorem q_42_34 : ¬ FinImplies Eq161 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_35 : FinImplies Eq161 Eq103 := (atomic_161_9.toFin.trans atomic_9_103.toFin)
theorem q_42_36 : ¬ FinImplies Eq161 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_37 : ¬ FinImplies Eq161 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_38 : ¬ FinImplies Eq161 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_39 : ¬ FinImplies Eq161 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_40 : FinImplies Eq161 Eq158 := (atomic_161_9.toFin.trans atomic_9_158.toFin)
theorem q_42_41 : ¬ FinImplies Eq161 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_42 : FinImplies Eq161 Eq161 := fun _ _ _ h => h
theorem q_42_43 : ¬ FinImplies Eq161 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_44 : ¬ FinImplies Eq161 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_45 : ¬ FinImplies Eq161 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_46 : ¬ FinImplies Eq161 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_47 : ¬ FinImplies Eq161 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_48 : ¬ FinImplies Eq161 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_49 : ¬ FinImplies Eq161 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_50 : ¬ FinImplies Eq161 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_51 : ¬ FinImplies Eq161 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_52 : ¬ FinImplies Eq161 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_53 : ¬ FinImplies Eq161 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_54 : ¬ FinImplies Eq161 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_55 : ¬ FinImplies Eq161 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_56 : ¬ FinImplies Eq161 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_57 : ¬ FinImplies Eq161 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_58 : ¬ FinImplies Eq161 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_59 : ¬ FinImplies Eq161 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_60 : ¬ FinImplies Eq161 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_61 : ¬ FinImplies Eq161 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_62 : ¬ FinImplies Eq161 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_63 : ¬ FinImplies Eq161 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_64 : ¬ FinImplies Eq161 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_65 : ¬ FinImplies Eq161 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_66 : ¬ FinImplies Eq161 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_67 : ¬ FinImplies Eq161 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_68 : ¬ FinImplies Eq161 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_69 : ¬ FinImplies Eq161 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_70 : ¬ FinImplies Eq161 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_71 : ¬ FinImplies Eq161 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_72 : ¬ FinImplies Eq161 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_73 : ¬ FinImplies Eq161 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_74 : ¬ FinImplies Eq161 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_75 : ¬ FinImplies Eq161 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_76 : ¬ FinImplies Eq161 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_77 : ¬ FinImplies Eq161 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_78 : ¬ FinImplies Eq161 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_79 : ¬ FinImplies Eq161 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_80 : ¬ FinImplies Eq161 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_81 : ¬ FinImplies Eq161 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_82 : ¬ FinImplies Eq161 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_83 : ¬ FinImplies Eq161 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_84 : FinImplies Eq161 Eq358 := ((atomic_161_9.toFin.trans atomic_9_360.toFin).trans atomic_360_358.toFin)
theorem q_42_85 : ¬ FinImplies Eq161 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_86 : FinImplies Eq161 Eq360 := (atomic_161_9.toFin.trans atomic_9_360.toFin)
theorem q_42_87 : ¬ FinImplies Eq161 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_88 : ¬ FinImplies Eq161 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_89 : ¬ FinImplies Eq161 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_90 : ¬ FinImplies Eq161 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_91 : ¬ FinImplies Eq161 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_92 : ¬ FinImplies Eq161 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_93 : ¬ FinImplies Eq161 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_94 : ¬ FinImplies Eq161 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_95 : ¬ FinImplies Eq161 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_96 : ¬ FinImplies Eq161 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_42_97 : FinImplies Eq161 Eq374 := (atomic_161_380.toFin.trans atomic_380_374.toFin)
theorem q_42_98 : FinImplies Eq161 Eq377 := (atomic_161_9.toFin.trans atomic_9_377.toFin)
theorem q_42_99 : ¬ FinImplies Eq161 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_100 : FinImplies Eq161 Eq380 := atomic_161_380.toFin
theorem q_42_101 : ¬ FinImplies Eq161 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_102 : ¬ FinImplies Eq161 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_42_103 : ¬ FinImplies Eq161 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq161 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_0 : FinImplies Eq165 Eq0 := ((atomic_165_363.toFin.trans atomic_363_358.toFin).trans atomic_358_0.toFin)
theorem q_43_1 : ¬ FinImplies Eq165 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_2 : ¬ FinImplies Eq165 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_3 : ¬ FinImplies Eq165 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_4 : ¬ FinImplies Eq165 Eq4 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_5 : FinImplies Eq165 Eq7 := (atomic_165_103.toFin.trans atomic_103_7.toFin)
theorem q_43_6 : ¬ FinImplies Eq165 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_7 : ¬ FinImplies Eq165 Eq9 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_8 : ¬ FinImplies Eq165 Eq12 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_9 : ¬ FinImplies Eq165 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_10 : ¬ FinImplies Eq165 Eq15 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_11 : ¬ FinImplies Eq165 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_12 : ¬ FinImplies Eq165 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_13 : ¬ FinImplies Eq165 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_14 : ¬ FinImplies Eq165 Eq27 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_15 : ¬ FinImplies Eq165 Eq30 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_16 : ¬ FinImplies Eq165 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_17 : ¬ FinImplies Eq165 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_18 : ¬ FinImplies Eq165 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_19 : ¬ FinImplies Eq165 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_20 : ¬ FinImplies Eq165 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_21 : ¬ FinImplies Eq165 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_22 : ¬ FinImplies Eq165 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_23 : ¬ FinImplies Eq165 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_24 : ¬ FinImplies Eq165 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_25 : ¬ FinImplies Eq165 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_26 : ¬ FinImplies Eq165 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_27 : ¬ FinImplies Eq165 Eq61 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_28 : ¬ FinImplies Eq165 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_29 : ¬ FinImplies Eq165 Eq64 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_30 : ¬ FinImplies Eq165 Eq71 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_31 : ¬ FinImplies Eq165 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_32 : ¬ FinImplies Eq165 Eq74 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_33 : ¬ FinImplies Eq165 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_34 : ¬ FinImplies Eq165 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_35 : FinImplies Eq165 Eq103 := atomic_165_103.toFin
theorem q_43_36 : ¬ FinImplies Eq165 Eq116 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_37 : ¬ FinImplies Eq165 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_38 : ¬ FinImplies Eq165 Eq123 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_39 : ¬ FinImplies Eq165 Eq137 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_40 : ¬ FinImplies Eq165 Eq158 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_41 : ¬ FinImplies Eq165 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_42 : ¬ FinImplies Eq165 Eq161 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_43 : FinImplies Eq165 Eq165 := fun _ _ _ h => h
theorem q_43_44 : ¬ FinImplies Eq165 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_45 : ¬ FinImplies Eq165 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_46 : ¬ FinImplies Eq165 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_47 : ¬ FinImplies Eq165 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_48 : ¬ FinImplies Eq165 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_49 : ¬ FinImplies Eq165 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_50 : ¬ FinImplies Eq165 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_51 : ¬ FinImplies Eq165 Eq217 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_52 : ¬ FinImplies Eq165 Eq220 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_53 : ¬ FinImplies Eq165 Eq223 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_54 : ¬ FinImplies Eq165 Eq227 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_55 : ¬ FinImplies Eq165 Eq230 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_56 : ¬ FinImplies Eq165 Eq237 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_57 : ¬ FinImplies Eq165 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_58 : ¬ FinImplies Eq165 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_59 : ¬ FinImplies Eq165 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_60 : ¬ FinImplies Eq165 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_61 : ¬ FinImplies Eq165 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_62 : ¬ FinImplies Eq165 Eq269 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_63 : ¬ FinImplies Eq165 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_64 : ¬ FinImplies Eq165 Eq272 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_65 : ¬ FinImplies Eq165 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_66 : ¬ FinImplies Eq165 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_67 : ¬ FinImplies Eq165 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_68 : ¬ FinImplies Eq165 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_69 : ¬ FinImplies Eq165 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_70 : ¬ FinImplies Eq165 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_71 : ¬ FinImplies Eq165 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_72 : ¬ FinImplies Eq165 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_73 : ¬ FinImplies Eq165 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_74 : ¬ FinImplies Eq165 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_75 : ¬ FinImplies Eq165 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_76 : ¬ FinImplies Eq165 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_77 : ¬ FinImplies Eq165 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_78 : ¬ FinImplies Eq165 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_79 : ¬ FinImplies Eq165 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_80 : ¬ FinImplies Eq165 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_81 : ¬ FinImplies Eq165 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_82 : ¬ FinImplies Eq165 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_83 : ¬ FinImplies Eq165 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_84 : FinImplies Eq165 Eq358 := (atomic_165_363.toFin.trans atomic_363_358.toFin)
theorem q_43_85 : ¬ FinImplies Eq165 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_86 : ¬ FinImplies Eq165 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_87 : ¬ FinImplies Eq165 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_88 : ¬ FinImplies Eq165 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_89 : FinImplies Eq165 Eq363 := atomic_165_363.toFin
theorem q_43_90 : ¬ FinImplies Eq165 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_91 : ¬ FinImplies Eq165 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_92 : ¬ FinImplies Eq165 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_93 : ¬ FinImplies Eq165 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_94 : ¬ FinImplies Eq165 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_95 : ¬ FinImplies Eq165 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_96 : ¬ FinImplies Eq165 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_97 : ¬ FinImplies Eq165 Eq374 := by
  intro h; have hb := @h 5 model25Magma model25_isShelf model25_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_98 : ¬ FinImplies Eq165 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_43_99 : ¬ FinImplies Eq165 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_100 : ¬ FinImplies Eq165 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq165 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_43_101 : ¬ FinImplies Eq165 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_43_102 : FinImplies Eq165 Eq384 := atomic_165_384.toFin
theorem q_43_103 : ¬ FinImplies Eq165 Eq394 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq165 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_44_0 : FinImplies Eq166 Eq0 := (((atomic_166_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_44_1 : ¬ FinImplies Eq166 Eq1 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_2 : FinImplies Eq166 Eq2 := atomic_166_2.toFin
theorem q_44_3 : ¬ FinImplies Eq166 Eq3 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_4 : ¬ FinImplies Eq166 Eq4 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_5 : FinImplies Eq166 Eq7 := (atomic_166_2.toFin.trans atomic_2_7.toFin)
theorem q_44_6 : ¬ FinImplies Eq166 Eq8 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_7 : ¬ FinImplies Eq166 Eq9 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_8 : ¬ FinImplies Eq166 Eq12 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_9 : ¬ FinImplies Eq166 Eq13 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_10 : ¬ FinImplies Eq166 Eq15 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_11 : FinImplies Eq166 Eq22 := (atomic_166_2.toFin.trans atomic_2_22.toFin)
theorem q_44_12 : ¬ FinImplies Eq166 Eq24 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_13 : ¬ FinImplies Eq166 Eq25 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_14 : ¬ FinImplies Eq166 Eq27 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_15 : ¬ FinImplies Eq166 Eq30 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_16 : ¬ FinImplies Eq166 Eq37 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_17 : ¬ FinImplies Eq166 Eq38 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_18 : ¬ FinImplies Eq166 Eq39 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_19 : ¬ FinImplies Eq166 Eq40 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_20 : ¬ FinImplies Eq166 Eq42 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_21 : FinImplies Eq166 Eq46 := (atomic_166_2.toFin.trans atomic_2_46.toFin)
theorem q_44_22 : ¬ FinImplies Eq166 Eq47 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_23 : ¬ FinImplies Eq166 Eq48 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_24 : ¬ FinImplies Eq166 Eq51 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_25 : ¬ FinImplies Eq166 Eq52 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_26 : ¬ FinImplies Eq166 Eq54 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_27 : ¬ FinImplies Eq166 Eq61 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_28 : ¬ FinImplies Eq166 Eq62 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_29 : ¬ FinImplies Eq166 Eq64 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_30 : ¬ FinImplies Eq166 Eq71 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_31 : ¬ FinImplies Eq166 Eq72 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_32 : ¬ FinImplies Eq166 Eq74 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_33 : ¬ FinImplies Eq166 Eq100 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_34 : ¬ FinImplies Eq166 Eq101 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_35 : ¬ FinImplies Eq166 Eq103 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_36 : ¬ FinImplies Eq166 Eq116 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_37 : ¬ FinImplies Eq166 Eq117 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_38 : ¬ FinImplies Eq166 Eq123 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_39 : ¬ FinImplies Eq166 Eq137 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_40 : ¬ FinImplies Eq166 Eq158 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_41 : ¬ FinImplies Eq166 Eq160 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_42 : ¬ FinImplies Eq166 Eq161 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_43 : ¬ FinImplies Eq166 Eq165 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_44 : FinImplies Eq166 Eq166 := fun _ _ _ h => h
theorem q_44_45 : FinImplies Eq166 Eq202 := ((atomic_166_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_44_46 : ¬ FinImplies Eq166 Eq204 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_47 : ¬ FinImplies Eq166 Eq205 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_48 : ¬ FinImplies Eq166 Eq207 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_49 : ¬ FinImplies Eq166 Eq208 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_50 : ¬ FinImplies Eq166 Eq210 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_51 : ¬ FinImplies Eq166 Eq217 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_52 : ¬ FinImplies Eq166 Eq220 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_53 : ¬ FinImplies Eq166 Eq223 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_54 : ¬ FinImplies Eq166 Eq227 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_55 : ¬ FinImplies Eq166 Eq230 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_56 : ¬ FinImplies Eq166 Eq237 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_57 : ¬ FinImplies Eq166 Eq256 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_58 : ¬ FinImplies Eq166 Eq259 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_59 : ¬ FinImplies Eq166 Eq262 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_60 : ¬ FinImplies Eq166 Eq263 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_61 : ¬ FinImplies Eq166 Eq265 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_62 : ¬ FinImplies Eq166 Eq269 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_63 : ¬ FinImplies Eq166 Eq270 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_64 : ¬ FinImplies Eq166 Eq272 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_65 : FinImplies Eq166 Eq306 := ((atomic_166_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_44_66 : ¬ FinImplies Eq166 Eq307 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_67 : ¬ FinImplies Eq166 Eq308 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_68 : ¬ FinImplies Eq166 Eq309 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_69 : ¬ FinImplies Eq166 Eq310 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_70 : ¬ FinImplies Eq166 Eq311 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_71 : ¬ FinImplies Eq166 Eq312 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_72 : ¬ FinImplies Eq166 Eq313 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_73 : ¬ FinImplies Eq166 Eq314 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_74 : ¬ FinImplies Eq166 Eq317 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_75 : ¬ FinImplies Eq166 Eq322 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_76 : ¬ FinImplies Eq166 Eq324 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_77 : FinImplies Eq166 Eq325 := (atomic_166_2.toFin.trans atomic_2_325.toFin)
theorem q_44_78 : ¬ FinImplies Eq166 Eq326 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_79 : ¬ FinImplies Eq166 Eq328 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_80 : ¬ FinImplies Eq166 Eq331 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_81 : ¬ FinImplies Eq166 Eq332 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_82 : ¬ FinImplies Eq166 Eq334 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_83 : ¬ FinImplies Eq166 Eq335 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_84 : FinImplies Eq166 Eq358 := ((atomic_166_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_44_85 : ¬ FinImplies Eq166 Eq359 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_86 : ¬ FinImplies Eq166 Eq360 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_87 : ¬ FinImplies Eq166 Eq361 := by
  intro h; have hb := @h 5 model24Magma model24_isShelf model24_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_88 : ¬ FinImplies Eq166 Eq362 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_89 : ¬ FinImplies Eq166 Eq363 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_90 : ¬ FinImplies Eq166 Eq364 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_91 : ¬ FinImplies Eq166 Eq365 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_92 : ¬ FinImplies Eq166 Eq366 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_93 : ¬ FinImplies Eq166 Eq367 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_94 : ¬ FinImplies Eq166 Eq369 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_95 : ¬ FinImplies Eq166 Eq370 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_96 : ¬ FinImplies Eq166 Eq371 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_44_97 : FinImplies Eq166 Eq374 := (atomic_166_2.toFin.trans atomic_2_374.toFin)
theorem q_44_98 : ¬ FinImplies Eq166 Eq377 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_99 : ¬ FinImplies Eq166 Eq378 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_100 : ¬ FinImplies Eq166 Eq380 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_101 : ¬ FinImplies Eq166 Eq383 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_102 : ¬ FinImplies Eq166 Eq384 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_44_103 : ¬ FinImplies Eq166 Eq394 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq166 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_0 : FinImplies Eq202 Eq0 := atomic_202_0.toFin
theorem q_45_1 : ¬ FinImplies Eq202 Eq1 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_2 : ¬ FinImplies Eq202 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq202 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_3 : ¬ FinImplies Eq202 Eq3 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_4 : ¬ FinImplies Eq202 Eq4 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_5 : ¬ FinImplies Eq202 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq202 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_6 : ¬ FinImplies Eq202 Eq8 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_7 : ¬ FinImplies Eq202 Eq9 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_8 : ¬ FinImplies Eq202 Eq12 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_9 : ¬ FinImplies Eq202 Eq13 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_10 : ¬ FinImplies Eq202 Eq15 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_11 : ¬ FinImplies Eq202 Eq22 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq202 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_12 : ¬ FinImplies Eq202 Eq24 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_13 : ¬ FinImplies Eq202 Eq25 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_14 : ¬ FinImplies Eq202 Eq27 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_15 : ¬ FinImplies Eq202 Eq30 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_16 : ¬ FinImplies Eq202 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_17 : ¬ FinImplies Eq202 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_18 : ¬ FinImplies Eq202 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_19 : ¬ FinImplies Eq202 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_20 : ¬ FinImplies Eq202 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_21 : ¬ FinImplies Eq202 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq202 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_22 : ¬ FinImplies Eq202 Eq47 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_23 : ¬ FinImplies Eq202 Eq48 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_24 : ¬ FinImplies Eq202 Eq51 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_25 : ¬ FinImplies Eq202 Eq52 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_26 : ¬ FinImplies Eq202 Eq54 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_27 : ¬ FinImplies Eq202 Eq61 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_28 : ¬ FinImplies Eq202 Eq62 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_29 : ¬ FinImplies Eq202 Eq64 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_30 : ¬ FinImplies Eq202 Eq71 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_31 : ¬ FinImplies Eq202 Eq72 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_32 : ¬ FinImplies Eq202 Eq74 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_33 : ¬ FinImplies Eq202 Eq100 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_34 : ¬ FinImplies Eq202 Eq101 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_35 : ¬ FinImplies Eq202 Eq103 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_36 : ¬ FinImplies Eq202 Eq116 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_37 : ¬ FinImplies Eq202 Eq117 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_38 : ¬ FinImplies Eq202 Eq123 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_39 : ¬ FinImplies Eq202 Eq137 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_40 : ¬ FinImplies Eq202 Eq158 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_41 : ¬ FinImplies Eq202 Eq160 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_42 : ¬ FinImplies Eq202 Eq161 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_43 : ¬ FinImplies Eq202 Eq165 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_44 : ¬ FinImplies Eq202 Eq166 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_45 : FinImplies Eq202 Eq202 := fun _ _ _ h => h
theorem q_45_46 : ¬ FinImplies Eq202 Eq204 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_47 : ¬ FinImplies Eq202 Eq205 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_48 : ¬ FinImplies Eq202 Eq207 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_49 : ¬ FinImplies Eq202 Eq208 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_50 : ¬ FinImplies Eq202 Eq210 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_51 : ¬ FinImplies Eq202 Eq217 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_52 : ¬ FinImplies Eq202 Eq220 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_53 : ¬ FinImplies Eq202 Eq223 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_54 : ¬ FinImplies Eq202 Eq227 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_55 : ¬ FinImplies Eq202 Eq230 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_56 : ¬ FinImplies Eq202 Eq237 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_57 : ¬ FinImplies Eq202 Eq256 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_58 : ¬ FinImplies Eq202 Eq259 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_59 : ¬ FinImplies Eq202 Eq262 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_60 : ¬ FinImplies Eq202 Eq263 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_61 : ¬ FinImplies Eq202 Eq265 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_62 : ¬ FinImplies Eq202 Eq269 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_63 : ¬ FinImplies Eq202 Eq270 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_64 : ¬ FinImplies Eq202 Eq272 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_65 : ¬ FinImplies Eq202 Eq306 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq202 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_66 : ¬ FinImplies Eq202 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_67 : ¬ FinImplies Eq202 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_68 : ¬ FinImplies Eq202 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_69 : ¬ FinImplies Eq202 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_70 : ¬ FinImplies Eq202 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_71 : ¬ FinImplies Eq202 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_72 : ¬ FinImplies Eq202 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_73 : ¬ FinImplies Eq202 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_74 : ¬ FinImplies Eq202 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_75 : ¬ FinImplies Eq202 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_76 : ¬ FinImplies Eq202 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_77 : ¬ FinImplies Eq202 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_78 : ¬ FinImplies Eq202 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_79 : ¬ FinImplies Eq202 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_80 : ¬ FinImplies Eq202 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_81 : ¬ FinImplies Eq202 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_82 : ¬ FinImplies Eq202 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_83 : ¬ FinImplies Eq202 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_84 : ¬ FinImplies Eq202 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq202 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_85 : ¬ FinImplies Eq202 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_86 : ¬ FinImplies Eq202 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_87 : ¬ FinImplies Eq202 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_88 : ¬ FinImplies Eq202 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_89 : ¬ FinImplies Eq202 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_90 : ¬ FinImplies Eq202 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_91 : ¬ FinImplies Eq202 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_92 : ¬ FinImplies Eq202 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_93 : ¬ FinImplies Eq202 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_94 : ¬ FinImplies Eq202 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_95 : ¬ FinImplies Eq202 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_96 : ¬ FinImplies Eq202 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_97 : ¬ FinImplies Eq202 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq202 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_98 : ¬ FinImplies Eq202 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_99 : ¬ FinImplies Eq202 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_100 : ¬ FinImplies Eq202 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_45_101 : ¬ FinImplies Eq202 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_102 : ¬ FinImplies Eq202 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq202 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_45_103 : ¬ FinImplies Eq202 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq202 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_0 : FinImplies Eq204 Eq0 := ((atomic_204_22.toFin.trans atomic_22_202.toFin).trans atomic_202_0.toFin)
theorem q_46_1 : ¬ FinImplies Eq204 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_2 : ¬ FinImplies Eq204 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_3 : ¬ FinImplies Eq204 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_4 : ¬ FinImplies Eq204 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_5 : ¬ FinImplies Eq204 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_6 : ¬ FinImplies Eq204 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_7 : ¬ FinImplies Eq204 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_8 : ¬ FinImplies Eq204 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_9 : ¬ FinImplies Eq204 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_10 : ¬ FinImplies Eq204 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_11 : FinImplies Eq204 Eq22 := atomic_204_22.toFin
theorem q_46_12 : ¬ FinImplies Eq204 Eq24 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq204 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_46_13 : ¬ FinImplies Eq204 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_14 : ¬ FinImplies Eq204 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_15 : ¬ FinImplies Eq204 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_16 : ¬ FinImplies Eq204 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_17 : ¬ FinImplies Eq204 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_18 : ¬ FinImplies Eq204 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_19 : ¬ FinImplies Eq204 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_20 : ¬ FinImplies Eq204 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_21 : ¬ FinImplies Eq204 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_22 : ¬ FinImplies Eq204 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_23 : ¬ FinImplies Eq204 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_24 : ¬ FinImplies Eq204 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_25 : ¬ FinImplies Eq204 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_26 : ¬ FinImplies Eq204 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_27 : ¬ FinImplies Eq204 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_28 : ¬ FinImplies Eq204 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_29 : ¬ FinImplies Eq204 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_30 : ¬ FinImplies Eq204 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_31 : ¬ FinImplies Eq204 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_32 : ¬ FinImplies Eq204 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_33 : ¬ FinImplies Eq204 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_34 : ¬ FinImplies Eq204 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_35 : ¬ FinImplies Eq204 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_36 : ¬ FinImplies Eq204 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_37 : ¬ FinImplies Eq204 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_38 : ¬ FinImplies Eq204 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_39 : ¬ FinImplies Eq204 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_40 : ¬ FinImplies Eq204 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_41 : ¬ FinImplies Eq204 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_42 : ¬ FinImplies Eq204 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_43 : ¬ FinImplies Eq204 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_44 : ¬ FinImplies Eq204 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_45 : FinImplies Eq204 Eq202 := (atomic_204_22.toFin.trans atomic_22_202.toFin)
theorem q_46_46 : FinImplies Eq204 Eq204 := fun _ _ _ h => h
theorem q_46_47 : ¬ FinImplies Eq204 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_48 : ¬ FinImplies Eq204 Eq207 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq204 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_46_49 : ¬ FinImplies Eq204 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_50 : ¬ FinImplies Eq204 Eq210 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq204 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_46_51 : ¬ FinImplies Eq204 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_52 : ¬ FinImplies Eq204 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_53 : ¬ FinImplies Eq204 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_54 : ¬ FinImplies Eq204 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_55 : ¬ FinImplies Eq204 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_56 : ¬ FinImplies Eq204 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_57 : ¬ FinImplies Eq204 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_58 : ¬ FinImplies Eq204 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_59 : ¬ FinImplies Eq204 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_60 : ¬ FinImplies Eq204 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_61 : ¬ FinImplies Eq204 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_62 : ¬ FinImplies Eq204 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_63 : ¬ FinImplies Eq204 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_64 : ¬ FinImplies Eq204 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_65 : FinImplies Eq204 Eq306 := (atomic_204_22.toFin.trans atomic_22_306.toFin)
theorem q_46_66 : ¬ FinImplies Eq204 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_67 : ¬ FinImplies Eq204 Eq308 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq204 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_46_68 : ¬ FinImplies Eq204 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_69 : ¬ FinImplies Eq204 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_70 : ¬ FinImplies Eq204 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_71 : ¬ FinImplies Eq204 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_72 : ¬ FinImplies Eq204 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_73 : ¬ FinImplies Eq204 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_74 : ¬ FinImplies Eq204 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_75 : ¬ FinImplies Eq204 Eq322 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq204 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_46_76 : ¬ FinImplies Eq204 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_77 : ¬ FinImplies Eq204 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_78 : ¬ FinImplies Eq204 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_79 : ¬ FinImplies Eq204 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_80 : ¬ FinImplies Eq204 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_81 : ¬ FinImplies Eq204 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_82 : ¬ FinImplies Eq204 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_83 : ¬ FinImplies Eq204 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_84 : ¬ FinImplies Eq204 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_85 : ¬ FinImplies Eq204 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_86 : ¬ FinImplies Eq204 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_87 : ¬ FinImplies Eq204 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_88 : ¬ FinImplies Eq204 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_89 : ¬ FinImplies Eq204 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_90 : ¬ FinImplies Eq204 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_91 : ¬ FinImplies Eq204 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_92 : ¬ FinImplies Eq204 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_93 : ¬ FinImplies Eq204 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_94 : ¬ FinImplies Eq204 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_95 : ¬ FinImplies Eq204 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_96 : ¬ FinImplies Eq204 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_46_97 : ¬ FinImplies Eq204 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_98 : ¬ FinImplies Eq204 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_99 : ¬ FinImplies Eq204 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_100 : ¬ FinImplies Eq204 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_101 : ¬ FinImplies Eq204 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_102 : ¬ FinImplies Eq204 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_46_103 : ¬ FinImplies Eq204 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq204 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_0 : FinImplies Eq205 Eq0 := (((atomic_205_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_47_1 : ¬ FinImplies Eq205 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_2 : FinImplies Eq205 Eq2 := atomic_205_2.toFin
theorem q_47_3 : ¬ FinImplies Eq205 Eq3 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_4 : ¬ FinImplies Eq205 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_5 : FinImplies Eq205 Eq7 := (atomic_205_2.toFin.trans atomic_2_7.toFin)
theorem q_47_6 : ¬ FinImplies Eq205 Eq8 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_7 : ¬ FinImplies Eq205 Eq9 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_8 : ¬ FinImplies Eq205 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_9 : ¬ FinImplies Eq205 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_10 : ¬ FinImplies Eq205 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_11 : FinImplies Eq205 Eq22 := (atomic_205_2.toFin.trans atomic_2_22.toFin)
theorem q_47_12 : ¬ FinImplies Eq205 Eq24 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_13 : ¬ FinImplies Eq205 Eq25 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_14 : ¬ FinImplies Eq205 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_15 : ¬ FinImplies Eq205 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_16 : ¬ FinImplies Eq205 Eq37 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_17 : ¬ FinImplies Eq205 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_18 : ¬ FinImplies Eq205 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_19 : ¬ FinImplies Eq205 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_20 : ¬ FinImplies Eq205 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_21 : FinImplies Eq205 Eq46 := (atomic_205_2.toFin.trans atomic_2_46.toFin)
theorem q_47_22 : ¬ FinImplies Eq205 Eq47 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_23 : ¬ FinImplies Eq205 Eq48 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_24 : ¬ FinImplies Eq205 Eq51 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_25 : ¬ FinImplies Eq205 Eq52 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_26 : ¬ FinImplies Eq205 Eq54 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_27 : ¬ FinImplies Eq205 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_28 : ¬ FinImplies Eq205 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_29 : ¬ FinImplies Eq205 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_30 : ¬ FinImplies Eq205 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_31 : ¬ FinImplies Eq205 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_32 : ¬ FinImplies Eq205 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_33 : ¬ FinImplies Eq205 Eq100 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_34 : ¬ FinImplies Eq205 Eq101 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_35 : ¬ FinImplies Eq205 Eq103 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_36 : ¬ FinImplies Eq205 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_37 : ¬ FinImplies Eq205 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_38 : ¬ FinImplies Eq205 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_39 : ¬ FinImplies Eq205 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_40 : ¬ FinImplies Eq205 Eq158 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_41 : ¬ FinImplies Eq205 Eq160 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_42 : ¬ FinImplies Eq205 Eq161 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_43 : ¬ FinImplies Eq205 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_44 : ¬ FinImplies Eq205 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_45 : FinImplies Eq205 Eq202 := ((atomic_205_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_47_46 : ¬ FinImplies Eq205 Eq204 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_47 : FinImplies Eq205 Eq205 := fun _ _ _ h => h
theorem q_47_48 : ¬ FinImplies Eq205 Eq207 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_49 : ¬ FinImplies Eq205 Eq208 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_50 : ¬ FinImplies Eq205 Eq210 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_51 : ¬ FinImplies Eq205 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_52 : ¬ FinImplies Eq205 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_53 : ¬ FinImplies Eq205 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_54 : ¬ FinImplies Eq205 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_55 : ¬ FinImplies Eq205 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_56 : ¬ FinImplies Eq205 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_57 : ¬ FinImplies Eq205 Eq256 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_58 : ¬ FinImplies Eq205 Eq259 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_59 : ¬ FinImplies Eq205 Eq262 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_60 : ¬ FinImplies Eq205 Eq263 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_61 : ¬ FinImplies Eq205 Eq265 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_62 : ¬ FinImplies Eq205 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_63 : ¬ FinImplies Eq205 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_64 : ¬ FinImplies Eq205 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_65 : FinImplies Eq205 Eq306 := ((atomic_205_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_47_66 : ¬ FinImplies Eq205 Eq307 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_67 : ¬ FinImplies Eq205 Eq308 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_68 : ¬ FinImplies Eq205 Eq309 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_69 : ¬ FinImplies Eq205 Eq310 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_70 : ¬ FinImplies Eq205 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_71 : ¬ FinImplies Eq205 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_72 : ¬ FinImplies Eq205 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_73 : ¬ FinImplies Eq205 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_74 : ¬ FinImplies Eq205 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_75 : ¬ FinImplies Eq205 Eq322 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_76 : ¬ FinImplies Eq205 Eq324 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_77 : FinImplies Eq205 Eq325 := (atomic_205_2.toFin.trans atomic_2_325.toFin)
theorem q_47_78 : ¬ FinImplies Eq205 Eq326 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_79 : ¬ FinImplies Eq205 Eq328 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_80 : ¬ FinImplies Eq205 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_81 : ¬ FinImplies Eq205 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_82 : ¬ FinImplies Eq205 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_83 : ¬ FinImplies Eq205 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_84 : FinImplies Eq205 Eq358 := ((atomic_205_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_47_85 : ¬ FinImplies Eq205 Eq359 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_86 : ¬ FinImplies Eq205 Eq360 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_87 : ¬ FinImplies Eq205 Eq361 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_88 : ¬ FinImplies Eq205 Eq362 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_89 : ¬ FinImplies Eq205 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_90 : ¬ FinImplies Eq205 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_91 : ¬ FinImplies Eq205 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_92 : ¬ FinImplies Eq205 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_93 : ¬ FinImplies Eq205 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_94 : ¬ FinImplies Eq205 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_95 : ¬ FinImplies Eq205 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_96 : ¬ FinImplies Eq205 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_47_97 : FinImplies Eq205 Eq374 := (atomic_205_2.toFin.trans atomic_2_374.toFin)
theorem q_47_98 : ¬ FinImplies Eq205 Eq377 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_99 : ¬ FinImplies Eq205 Eq378 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_100 : ¬ FinImplies Eq205 Eq380 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_101 : ¬ FinImplies Eq205 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_102 : ¬ FinImplies Eq205 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_47_103 : ¬ FinImplies Eq205 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq205 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_0 : FinImplies Eq207 Eq0 := ((atomic_207_22.toFin.trans atomic_22_202.toFin).trans atomic_202_0.toFin)
theorem q_48_1 : ¬ FinImplies Eq207 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_2 : ¬ FinImplies Eq207 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_3 : ¬ FinImplies Eq207 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_4 : ¬ FinImplies Eq207 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_5 : ¬ FinImplies Eq207 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_6 : ¬ FinImplies Eq207 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_7 : ¬ FinImplies Eq207 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_8 : ¬ FinImplies Eq207 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_9 : ¬ FinImplies Eq207 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_10 : ¬ FinImplies Eq207 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_11 : FinImplies Eq207 Eq22 := atomic_207_22.toFin
theorem q_48_12 : ¬ FinImplies Eq207 Eq24 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq207 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_13 : ¬ FinImplies Eq207 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_14 : ¬ FinImplies Eq207 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_15 : ¬ FinImplies Eq207 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_16 : ¬ FinImplies Eq207 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_17 : ¬ FinImplies Eq207 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_18 : ¬ FinImplies Eq207 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_19 : ¬ FinImplies Eq207 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_20 : ¬ FinImplies Eq207 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_21 : ¬ FinImplies Eq207 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_22 : ¬ FinImplies Eq207 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_23 : ¬ FinImplies Eq207 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_24 : ¬ FinImplies Eq207 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_25 : ¬ FinImplies Eq207 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_26 : ¬ FinImplies Eq207 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_27 : ¬ FinImplies Eq207 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_28 : ¬ FinImplies Eq207 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_29 : ¬ FinImplies Eq207 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_30 : ¬ FinImplies Eq207 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_31 : ¬ FinImplies Eq207 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_32 : ¬ FinImplies Eq207 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_33 : ¬ FinImplies Eq207 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_34 : ¬ FinImplies Eq207 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_35 : ¬ FinImplies Eq207 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_36 : ¬ FinImplies Eq207 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_37 : ¬ FinImplies Eq207 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_38 : ¬ FinImplies Eq207 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_39 : ¬ FinImplies Eq207 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_40 : ¬ FinImplies Eq207 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_41 : ¬ FinImplies Eq207 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_42 : ¬ FinImplies Eq207 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_43 : ¬ FinImplies Eq207 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_44 : ¬ FinImplies Eq207 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_45 : FinImplies Eq207 Eq202 := (atomic_207_22.toFin.trans atomic_22_202.toFin)
theorem q_48_46 : ¬ FinImplies Eq207 Eq204 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq207 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_47 : ¬ FinImplies Eq207 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_48 : FinImplies Eq207 Eq207 := fun _ _ _ h => h
theorem q_48_49 : ¬ FinImplies Eq207 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_50 : ¬ FinImplies Eq207 Eq210 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq207 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_48_51 : ¬ FinImplies Eq207 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_52 : ¬ FinImplies Eq207 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_53 : ¬ FinImplies Eq207 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_54 : ¬ FinImplies Eq207 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_55 : ¬ FinImplies Eq207 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_56 : ¬ FinImplies Eq207 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_57 : ¬ FinImplies Eq207 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_58 : ¬ FinImplies Eq207 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_59 : ¬ FinImplies Eq207 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_60 : ¬ FinImplies Eq207 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_61 : ¬ FinImplies Eq207 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_62 : ¬ FinImplies Eq207 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_63 : ¬ FinImplies Eq207 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_64 : ¬ FinImplies Eq207 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_65 : FinImplies Eq207 Eq306 := (atomic_207_22.toFin.trans atomic_22_306.toFin)
theorem q_48_66 : ¬ FinImplies Eq207 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_67 : ¬ FinImplies Eq207 Eq308 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq207 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_68 : ¬ FinImplies Eq207 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_69 : ¬ FinImplies Eq207 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_70 : ¬ FinImplies Eq207 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_71 : ¬ FinImplies Eq207 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_72 : ¬ FinImplies Eq207 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_73 : ¬ FinImplies Eq207 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_74 : ¬ FinImplies Eq207 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_75 : ¬ FinImplies Eq207 Eq322 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq207 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_76 : ¬ FinImplies Eq207 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_77 : ¬ FinImplies Eq207 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_78 : ¬ FinImplies Eq207 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_79 : ¬ FinImplies Eq207 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_80 : ¬ FinImplies Eq207 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_81 : ¬ FinImplies Eq207 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_82 : ¬ FinImplies Eq207 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_83 : ¬ FinImplies Eq207 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_84 : ¬ FinImplies Eq207 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_85 : ¬ FinImplies Eq207 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_86 : ¬ FinImplies Eq207 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_87 : ¬ FinImplies Eq207 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_88 : ¬ FinImplies Eq207 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_89 : ¬ FinImplies Eq207 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_90 : ¬ FinImplies Eq207 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_91 : ¬ FinImplies Eq207 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_92 : ¬ FinImplies Eq207 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_93 : ¬ FinImplies Eq207 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_94 : ¬ FinImplies Eq207 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_95 : ¬ FinImplies Eq207 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_96 : ¬ FinImplies Eq207 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_48_97 : ¬ FinImplies Eq207 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_98 : ¬ FinImplies Eq207 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_99 : ¬ FinImplies Eq207 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_100 : ¬ FinImplies Eq207 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_101 : ¬ FinImplies Eq207 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_102 : ¬ FinImplies Eq207 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_48_103 : ¬ FinImplies Eq207 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq207 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_42 (cj : Fin 104) : Bool :=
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
              true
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

def qRowBool_43 (cj : Fin 104) : Bool :=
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

def qRowBool_44 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_45 (cj : Fin 104) : Bool :=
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

def qRowBool_46 (cj : Fin 104) : Bool :=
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

def qRowBool_47 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_48 (cj : Fin 104) : Bool :=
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
                true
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

end

end SelfDistributive.QuotientMatrix
