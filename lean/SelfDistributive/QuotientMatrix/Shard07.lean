module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 07 (classes 49..55, 728 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_49_0 : FinImplies Eq208 Eq0 := (((atomic_208_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_49_1 : ¬ FinImplies Eq208 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_2 : FinImplies Eq208 Eq2 := atomic_208_2.toFin
theorem q_49_3 : ¬ FinImplies Eq208 Eq3 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_4 : ¬ FinImplies Eq208 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_5 : FinImplies Eq208 Eq7 := (atomic_208_2.toFin.trans atomic_2_7.toFin)
theorem q_49_6 : ¬ FinImplies Eq208 Eq8 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_7 : ¬ FinImplies Eq208 Eq9 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_8 : ¬ FinImplies Eq208 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_9 : ¬ FinImplies Eq208 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_10 : ¬ FinImplies Eq208 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_11 : FinImplies Eq208 Eq22 := (atomic_208_2.toFin.trans atomic_2_22.toFin)
theorem q_49_12 : ¬ FinImplies Eq208 Eq24 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_13 : ¬ FinImplies Eq208 Eq25 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_14 : ¬ FinImplies Eq208 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_15 : ¬ FinImplies Eq208 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_16 : ¬ FinImplies Eq208 Eq37 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_17 : ¬ FinImplies Eq208 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_18 : ¬ FinImplies Eq208 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_19 : ¬ FinImplies Eq208 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_20 : ¬ FinImplies Eq208 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_21 : FinImplies Eq208 Eq46 := (atomic_208_2.toFin.trans atomic_2_46.toFin)
theorem q_49_22 : ¬ FinImplies Eq208 Eq47 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_23 : ¬ FinImplies Eq208 Eq48 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_24 : ¬ FinImplies Eq208 Eq51 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_25 : ¬ FinImplies Eq208 Eq52 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_26 : ¬ FinImplies Eq208 Eq54 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_27 : ¬ FinImplies Eq208 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_28 : ¬ FinImplies Eq208 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_29 : ¬ FinImplies Eq208 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_30 : ¬ FinImplies Eq208 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_31 : ¬ FinImplies Eq208 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_32 : ¬ FinImplies Eq208 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_33 : ¬ FinImplies Eq208 Eq100 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_34 : ¬ FinImplies Eq208 Eq101 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_35 : ¬ FinImplies Eq208 Eq103 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_36 : ¬ FinImplies Eq208 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_37 : ¬ FinImplies Eq208 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_38 : ¬ FinImplies Eq208 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_39 : ¬ FinImplies Eq208 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_40 : ¬ FinImplies Eq208 Eq158 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_41 : ¬ FinImplies Eq208 Eq160 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_42 : ¬ FinImplies Eq208 Eq161 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_43 : ¬ FinImplies Eq208 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_44 : ¬ FinImplies Eq208 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_45 : FinImplies Eq208 Eq202 := ((atomic_208_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_49_46 : ¬ FinImplies Eq208 Eq204 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_47 : ¬ FinImplies Eq208 Eq205 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_48 : ¬ FinImplies Eq208 Eq207 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_49 : FinImplies Eq208 Eq208 := fun _ _ _ h => h
theorem q_49_50 : ¬ FinImplies Eq208 Eq210 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_51 : ¬ FinImplies Eq208 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_52 : ¬ FinImplies Eq208 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_53 : ¬ FinImplies Eq208 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_54 : ¬ FinImplies Eq208 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_55 : ¬ FinImplies Eq208 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_56 : ¬ FinImplies Eq208 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_57 : ¬ FinImplies Eq208 Eq256 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_58 : ¬ FinImplies Eq208 Eq259 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_59 : ¬ FinImplies Eq208 Eq262 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_60 : ¬ FinImplies Eq208 Eq263 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_61 : ¬ FinImplies Eq208 Eq265 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_62 : ¬ FinImplies Eq208 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_63 : ¬ FinImplies Eq208 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_64 : ¬ FinImplies Eq208 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_65 : FinImplies Eq208 Eq306 := ((atomic_208_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_49_66 : ¬ FinImplies Eq208 Eq307 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_67 : ¬ FinImplies Eq208 Eq308 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_68 : ¬ FinImplies Eq208 Eq309 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_69 : ¬ FinImplies Eq208 Eq310 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_70 : ¬ FinImplies Eq208 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_71 : ¬ FinImplies Eq208 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_72 : ¬ FinImplies Eq208 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_73 : ¬ FinImplies Eq208 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_74 : ¬ FinImplies Eq208 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_75 : ¬ FinImplies Eq208 Eq322 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_76 : ¬ FinImplies Eq208 Eq324 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_77 : FinImplies Eq208 Eq325 := (atomic_208_2.toFin.trans atomic_2_325.toFin)
theorem q_49_78 : ¬ FinImplies Eq208 Eq326 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_79 : ¬ FinImplies Eq208 Eq328 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_80 : ¬ FinImplies Eq208 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_81 : ¬ FinImplies Eq208 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_82 : ¬ FinImplies Eq208 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_83 : ¬ FinImplies Eq208 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_84 : FinImplies Eq208 Eq358 := ((atomic_208_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_49_85 : ¬ FinImplies Eq208 Eq359 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_86 : ¬ FinImplies Eq208 Eq360 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_87 : ¬ FinImplies Eq208 Eq361 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_88 : ¬ FinImplies Eq208 Eq362 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_89 : ¬ FinImplies Eq208 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_90 : ¬ FinImplies Eq208 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_91 : ¬ FinImplies Eq208 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_92 : ¬ FinImplies Eq208 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_93 : ¬ FinImplies Eq208 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_94 : ¬ FinImplies Eq208 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_95 : ¬ FinImplies Eq208 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_96 : ¬ FinImplies Eq208 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_97 : FinImplies Eq208 Eq374 := (atomic_208_2.toFin.trans atomic_2_374.toFin)
theorem q_49_98 : ¬ FinImplies Eq208 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_99 : ¬ FinImplies Eq208 Eq378 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_100 : ¬ FinImplies Eq208 Eq380 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq208 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_49_101 : ¬ FinImplies Eq208 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_102 : ¬ FinImplies Eq208 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_49_103 : ¬ FinImplies Eq208 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq208 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_0 : FinImplies Eq210 Eq0 := (atomic_210_202.toFin.trans atomic_202_0.toFin)
theorem q_50_1 : ¬ FinImplies Eq210 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_2 : ¬ FinImplies Eq210 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_3 : ¬ FinImplies Eq210 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_4 : ¬ FinImplies Eq210 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_5 : ¬ FinImplies Eq210 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_6 : ¬ FinImplies Eq210 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_7 : ¬ FinImplies Eq210 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_8 : ¬ FinImplies Eq210 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_9 : ¬ FinImplies Eq210 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_10 : ¬ FinImplies Eq210 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_11 : ¬ FinImplies Eq210 Eq22 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq210 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_12 : ¬ FinImplies Eq210 Eq24 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq210 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_13 : ¬ FinImplies Eq210 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_14 : ¬ FinImplies Eq210 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_15 : ¬ FinImplies Eq210 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_16 : ¬ FinImplies Eq210 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_17 : ¬ FinImplies Eq210 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_18 : ¬ FinImplies Eq210 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_19 : ¬ FinImplies Eq210 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_20 : ¬ FinImplies Eq210 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_21 : ¬ FinImplies Eq210 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_22 : ¬ FinImplies Eq210 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_23 : ¬ FinImplies Eq210 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_24 : ¬ FinImplies Eq210 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_25 : ¬ FinImplies Eq210 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_26 : ¬ FinImplies Eq210 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_27 : ¬ FinImplies Eq210 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_28 : ¬ FinImplies Eq210 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_29 : ¬ FinImplies Eq210 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_30 : ¬ FinImplies Eq210 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_31 : ¬ FinImplies Eq210 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_32 : ¬ FinImplies Eq210 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_33 : ¬ FinImplies Eq210 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_34 : ¬ FinImplies Eq210 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_35 : ¬ FinImplies Eq210 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_36 : ¬ FinImplies Eq210 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_37 : ¬ FinImplies Eq210 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_38 : ¬ FinImplies Eq210 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_39 : ¬ FinImplies Eq210 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_40 : ¬ FinImplies Eq210 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_41 : ¬ FinImplies Eq210 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_42 : ¬ FinImplies Eq210 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_43 : ¬ FinImplies Eq210 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_44 : ¬ FinImplies Eq210 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_45 : FinImplies Eq210 Eq202 := atomic_210_202.toFin
theorem q_50_46 : ¬ FinImplies Eq210 Eq204 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq210 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_47 : ¬ FinImplies Eq210 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_48 : ¬ FinImplies Eq210 Eq207 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_49 : ¬ FinImplies Eq210 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_50 : FinImplies Eq210 Eq210 := fun _ _ _ h => h
theorem q_50_51 : ¬ FinImplies Eq210 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_52 : ¬ FinImplies Eq210 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_53 : ¬ FinImplies Eq210 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_54 : ¬ FinImplies Eq210 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_55 : ¬ FinImplies Eq210 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_56 : ¬ FinImplies Eq210 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_57 : ¬ FinImplies Eq210 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_58 : ¬ FinImplies Eq210 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_59 : ¬ FinImplies Eq210 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_60 : ¬ FinImplies Eq210 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_61 : ¬ FinImplies Eq210 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_62 : ¬ FinImplies Eq210 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_63 : ¬ FinImplies Eq210 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_64 : ¬ FinImplies Eq210 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_65 : ¬ FinImplies Eq210 Eq306 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq210 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_66 : ¬ FinImplies Eq210 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_67 : ¬ FinImplies Eq210 Eq308 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq210 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_68 : ¬ FinImplies Eq210 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_69 : ¬ FinImplies Eq210 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_70 : ¬ FinImplies Eq210 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_71 : ¬ FinImplies Eq210 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_72 : ¬ FinImplies Eq210 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_73 : ¬ FinImplies Eq210 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_74 : ¬ FinImplies Eq210 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_75 : ¬ FinImplies Eq210 Eq322 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq210 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_76 : ¬ FinImplies Eq210 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_77 : ¬ FinImplies Eq210 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_78 : ¬ FinImplies Eq210 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_79 : ¬ FinImplies Eq210 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_80 : ¬ FinImplies Eq210 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_81 : ¬ FinImplies Eq210 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_82 : ¬ FinImplies Eq210 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_83 : ¬ FinImplies Eq210 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_84 : ¬ FinImplies Eq210 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_85 : ¬ FinImplies Eq210 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_86 : ¬ FinImplies Eq210 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_87 : ¬ FinImplies Eq210 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_88 : ¬ FinImplies Eq210 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_89 : ¬ FinImplies Eq210 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_90 : ¬ FinImplies Eq210 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_91 : ¬ FinImplies Eq210 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_92 : ¬ FinImplies Eq210 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_93 : ¬ FinImplies Eq210 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_94 : ¬ FinImplies Eq210 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_95 : ¬ FinImplies Eq210 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_96 : ¬ FinImplies Eq210 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_50_97 : ¬ FinImplies Eq210 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_98 : ¬ FinImplies Eq210 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_99 : ¬ FinImplies Eq210 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_100 : ¬ FinImplies Eq210 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_101 : ¬ FinImplies Eq210 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_102 : ¬ FinImplies Eq210 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_50_103 : ¬ FinImplies Eq210 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq210 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_0 : FinImplies Eq217 Eq0 := (((atomic_217_207.toFin.trans atomic_207_22.toFin).trans atomic_22_202.toFin).trans atomic_202_0.toFin)
theorem q_51_1 : ¬ FinImplies Eq217 Eq1 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_2 : ¬ FinImplies Eq217 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_3 : ¬ FinImplies Eq217 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_4 : ¬ FinImplies Eq217 Eq4 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_5 : ¬ FinImplies Eq217 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_6 : ¬ FinImplies Eq217 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_7 : ¬ FinImplies Eq217 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_8 : ¬ FinImplies Eq217 Eq12 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_9 : ¬ FinImplies Eq217 Eq13 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_10 : ¬ FinImplies Eq217 Eq15 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_11 : FinImplies Eq217 Eq22 := (atomic_217_207.toFin.trans atomic_207_22.toFin)
theorem q_51_12 : ¬ FinImplies Eq217 Eq24 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq217 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_13 : ¬ FinImplies Eq217 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_14 : ¬ FinImplies Eq217 Eq27 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_15 : ¬ FinImplies Eq217 Eq30 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq217 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_51_16 : ¬ FinImplies Eq217 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_17 : ¬ FinImplies Eq217 Eq38 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_18 : ¬ FinImplies Eq217 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_19 : ¬ FinImplies Eq217 Eq40 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_20 : ¬ FinImplies Eq217 Eq42 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_21 : ¬ FinImplies Eq217 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_22 : ¬ FinImplies Eq217 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_23 : ¬ FinImplies Eq217 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_24 : ¬ FinImplies Eq217 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_25 : ¬ FinImplies Eq217 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_26 : ¬ FinImplies Eq217 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_27 : ¬ FinImplies Eq217 Eq61 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_28 : ¬ FinImplies Eq217 Eq62 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_29 : ¬ FinImplies Eq217 Eq64 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_30 : ¬ FinImplies Eq217 Eq71 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_31 : ¬ FinImplies Eq217 Eq72 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_32 : ¬ FinImplies Eq217 Eq74 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_33 : ¬ FinImplies Eq217 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_34 : ¬ FinImplies Eq217 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_35 : ¬ FinImplies Eq217 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_36 : ¬ FinImplies Eq217 Eq116 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_37 : ¬ FinImplies Eq217 Eq117 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_38 : ¬ FinImplies Eq217 Eq123 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_39 : ¬ FinImplies Eq217 Eq137 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_40 : ¬ FinImplies Eq217 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_41 : ¬ FinImplies Eq217 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_42 : ¬ FinImplies Eq217 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_43 : ¬ FinImplies Eq217 Eq165 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_44 : ¬ FinImplies Eq217 Eq166 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_45 : FinImplies Eq217 Eq202 := ((atomic_217_207.toFin.trans atomic_207_22.toFin).trans atomic_22_202.toFin)
theorem q_51_46 : ¬ FinImplies Eq217 Eq204 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq217 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_47 : ¬ FinImplies Eq217 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_48 : FinImplies Eq217 Eq207 := atomic_217_207.toFin
theorem q_51_49 : ¬ FinImplies Eq217 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_50 : ¬ FinImplies Eq217 Eq210 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq217 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_51_51 : FinImplies Eq217 Eq217 := fun _ _ _ h => h
theorem q_51_52 : ¬ FinImplies Eq217 Eq220 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq217 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_51_53 : ¬ FinImplies Eq217 Eq223 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq217 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_54 : ¬ FinImplies Eq217 Eq227 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_55 : ¬ FinImplies Eq217 Eq230 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq217 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_51_56 : ¬ FinImplies Eq217 Eq237 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_57 : ¬ FinImplies Eq217 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_58 : ¬ FinImplies Eq217 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_59 : ¬ FinImplies Eq217 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_60 : ¬ FinImplies Eq217 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_61 : ¬ FinImplies Eq217 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_62 : ¬ FinImplies Eq217 Eq269 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_63 : ¬ FinImplies Eq217 Eq270 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_64 : ¬ FinImplies Eq217 Eq272 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_65 : FinImplies Eq217 Eq306 := ((atomic_217_207.toFin.trans atomic_207_22.toFin).trans atomic_22_306.toFin)
theorem q_51_66 : ¬ FinImplies Eq217 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_67 : ¬ FinImplies Eq217 Eq308 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq217 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_68 : ¬ FinImplies Eq217 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_69 : ¬ FinImplies Eq217 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_70 : ¬ FinImplies Eq217 Eq311 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq217 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_71 : ¬ FinImplies Eq217 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_72 : ¬ FinImplies Eq217 Eq313 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_73 : ¬ FinImplies Eq217 Eq314 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_74 : ¬ FinImplies Eq217 Eq317 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_75 : ¬ FinImplies Eq217 Eq322 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq217 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_76 : ¬ FinImplies Eq217 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_77 : ¬ FinImplies Eq217 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_78 : ¬ FinImplies Eq217 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_79 : ¬ FinImplies Eq217 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_80 : ¬ FinImplies Eq217 Eq331 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_81 : ¬ FinImplies Eq217 Eq332 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_82 : ¬ FinImplies Eq217 Eq334 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_83 : ¬ FinImplies Eq217 Eq335 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_84 : ¬ FinImplies Eq217 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_85 : ¬ FinImplies Eq217 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_86 : ¬ FinImplies Eq217 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_87 : ¬ FinImplies Eq217 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_88 : ¬ FinImplies Eq217 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_89 : ¬ FinImplies Eq217 Eq363 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_90 : ¬ FinImplies Eq217 Eq364 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_91 : ¬ FinImplies Eq217 Eq365 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_92 : ¬ FinImplies Eq217 Eq366 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_93 : ¬ FinImplies Eq217 Eq367 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_94 : ¬ FinImplies Eq217 Eq369 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_95 : ¬ FinImplies Eq217 Eq370 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_51_96 : ¬ FinImplies Eq217 Eq371 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_97 : ¬ FinImplies Eq217 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_98 : ¬ FinImplies Eq217 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_99 : ¬ FinImplies Eq217 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_100 : ¬ FinImplies Eq217 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_101 : ¬ FinImplies Eq217 Eq383 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_102 : ¬ FinImplies Eq217 Eq384 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_51_103 : ¬ FinImplies Eq217 Eq394 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq217 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_0 : FinImplies Eq220 Eq0 := ((atomic_220_22.toFin.trans atomic_22_202.toFin).trans atomic_202_0.toFin)
theorem q_52_1 : ¬ FinImplies Eq220 Eq1 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_2 : ¬ FinImplies Eq220 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_3 : ¬ FinImplies Eq220 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_4 : ¬ FinImplies Eq220 Eq4 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_5 : ¬ FinImplies Eq220 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_6 : ¬ FinImplies Eq220 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_7 : ¬ FinImplies Eq220 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_8 : ¬ FinImplies Eq220 Eq12 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_9 : ¬ FinImplies Eq220 Eq13 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_10 : ¬ FinImplies Eq220 Eq15 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_11 : FinImplies Eq220 Eq22 := atomic_220_22.toFin
theorem q_52_12 : ¬ FinImplies Eq220 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_13 : ¬ FinImplies Eq220 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_14 : ¬ FinImplies Eq220 Eq27 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_15 : ¬ FinImplies Eq220 Eq30 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_16 : ¬ FinImplies Eq220 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_17 : ¬ FinImplies Eq220 Eq38 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_18 : ¬ FinImplies Eq220 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_19 : ¬ FinImplies Eq220 Eq40 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_20 : ¬ FinImplies Eq220 Eq42 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_21 : ¬ FinImplies Eq220 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_22 : ¬ FinImplies Eq220 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_23 : ¬ FinImplies Eq220 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_24 : ¬ FinImplies Eq220 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_25 : ¬ FinImplies Eq220 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_26 : ¬ FinImplies Eq220 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_27 : ¬ FinImplies Eq220 Eq61 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_28 : ¬ FinImplies Eq220 Eq62 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_29 : ¬ FinImplies Eq220 Eq64 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_30 : ¬ FinImplies Eq220 Eq71 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_31 : ¬ FinImplies Eq220 Eq72 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_32 : ¬ FinImplies Eq220 Eq74 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_33 : ¬ FinImplies Eq220 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_34 : ¬ FinImplies Eq220 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_35 : ¬ FinImplies Eq220 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_36 : ¬ FinImplies Eq220 Eq116 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_37 : ¬ FinImplies Eq220 Eq117 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_38 : ¬ FinImplies Eq220 Eq123 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_39 : ¬ FinImplies Eq220 Eq137 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_40 : ¬ FinImplies Eq220 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_41 : ¬ FinImplies Eq220 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_42 : ¬ FinImplies Eq220 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_43 : ¬ FinImplies Eq220 Eq165 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_44 : ¬ FinImplies Eq220 Eq166 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_45 : FinImplies Eq220 Eq202 := (atomic_220_22.toFin.trans atomic_22_202.toFin)
theorem q_52_46 : ¬ FinImplies Eq220 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_47 : ¬ FinImplies Eq220 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_48 : ¬ FinImplies Eq220 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_49 : ¬ FinImplies Eq220 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_50 : ¬ FinImplies Eq220 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_51 : ¬ FinImplies Eq220 Eq217 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_52 : FinImplies Eq220 Eq220 := fun _ _ _ h => h
theorem q_52_53 : ¬ FinImplies Eq220 Eq223 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_54 : ¬ FinImplies Eq220 Eq227 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_55 : ¬ FinImplies Eq220 Eq230 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_56 : ¬ FinImplies Eq220 Eq237 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_57 : ¬ FinImplies Eq220 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_58 : ¬ FinImplies Eq220 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_59 : ¬ FinImplies Eq220 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_60 : ¬ FinImplies Eq220 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_61 : ¬ FinImplies Eq220 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_62 : ¬ FinImplies Eq220 Eq269 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_63 : ¬ FinImplies Eq220 Eq270 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_64 : ¬ FinImplies Eq220 Eq272 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_65 : FinImplies Eq220 Eq306 := (atomic_220_22.toFin.trans atomic_22_306.toFin)
theorem q_52_66 : ¬ FinImplies Eq220 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_67 : ¬ FinImplies Eq220 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_68 : ¬ FinImplies Eq220 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_69 : ¬ FinImplies Eq220 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_70 : ¬ FinImplies Eq220 Eq311 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_71 : ¬ FinImplies Eq220 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_72 : ¬ FinImplies Eq220 Eq313 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_73 : ¬ FinImplies Eq220 Eq314 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_74 : ¬ FinImplies Eq220 Eq317 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_75 : ¬ FinImplies Eq220 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_76 : ¬ FinImplies Eq220 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_77 : ¬ FinImplies Eq220 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_78 : ¬ FinImplies Eq220 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_79 : ¬ FinImplies Eq220 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_80 : ¬ FinImplies Eq220 Eq331 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_81 : ¬ FinImplies Eq220 Eq332 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_82 : ¬ FinImplies Eq220 Eq334 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_83 : ¬ FinImplies Eq220 Eq335 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_84 : ¬ FinImplies Eq220 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_85 : ¬ FinImplies Eq220 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_86 : ¬ FinImplies Eq220 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_87 : ¬ FinImplies Eq220 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_88 : ¬ FinImplies Eq220 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_89 : ¬ FinImplies Eq220 Eq363 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_90 : ¬ FinImplies Eq220 Eq364 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_91 : ¬ FinImplies Eq220 Eq365 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_92 : ¬ FinImplies Eq220 Eq366 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_93 : ¬ FinImplies Eq220 Eq367 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_94 : ¬ FinImplies Eq220 Eq369 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_95 : ¬ FinImplies Eq220 Eq370 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_52_96 : ¬ FinImplies Eq220 Eq371 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_97 : ¬ FinImplies Eq220 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_98 : ¬ FinImplies Eq220 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_99 : ¬ FinImplies Eq220 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_100 : ¬ FinImplies Eq220 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_101 : ¬ FinImplies Eq220 Eq383 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_102 : ¬ FinImplies Eq220 Eq384 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_52_103 : ¬ FinImplies Eq220 Eq394 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq220 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_0 : FinImplies Eq223 Eq0 := (((atomic_223_24.toFin.trans atomic_24_210.toFin).trans atomic_210_202.toFin).trans atomic_202_0.toFin)
theorem q_53_1 : ¬ FinImplies Eq223 Eq1 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_2 : ¬ FinImplies Eq223 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_3 : ¬ FinImplies Eq223 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_4 : ¬ FinImplies Eq223 Eq4 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_5 : ¬ FinImplies Eq223 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_6 : ¬ FinImplies Eq223 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_7 : ¬ FinImplies Eq223 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_8 : ¬ FinImplies Eq223 Eq12 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_9 : ¬ FinImplies Eq223 Eq13 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_10 : ¬ FinImplies Eq223 Eq15 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_11 : FinImplies Eq223 Eq22 := ((atomic_223_24.toFin.trans atomic_24_204.toFin).trans atomic_204_22.toFin)
theorem q_53_12 : FinImplies Eq223 Eq24 := atomic_223_24.toFin
theorem q_53_13 : ¬ FinImplies Eq223 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_14 : ¬ FinImplies Eq223 Eq27 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_15 : FinImplies Eq223 Eq30 := atomic_223_30.toFin
theorem q_53_16 : ¬ FinImplies Eq223 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_17 : ¬ FinImplies Eq223 Eq38 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_18 : ¬ FinImplies Eq223 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_19 : ¬ FinImplies Eq223 Eq40 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_20 : ¬ FinImplies Eq223 Eq42 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_21 : ¬ FinImplies Eq223 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_22 : ¬ FinImplies Eq223 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_23 : ¬ FinImplies Eq223 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_24 : ¬ FinImplies Eq223 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_25 : ¬ FinImplies Eq223 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_26 : ¬ FinImplies Eq223 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_27 : ¬ FinImplies Eq223 Eq61 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_28 : ¬ FinImplies Eq223 Eq62 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_29 : ¬ FinImplies Eq223 Eq64 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_30 : ¬ FinImplies Eq223 Eq71 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_31 : ¬ FinImplies Eq223 Eq72 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_32 : ¬ FinImplies Eq223 Eq74 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_33 : ¬ FinImplies Eq223 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_34 : ¬ FinImplies Eq223 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_35 : ¬ FinImplies Eq223 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_36 : ¬ FinImplies Eq223 Eq116 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_37 : ¬ FinImplies Eq223 Eq117 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_38 : ¬ FinImplies Eq223 Eq123 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_39 : ¬ FinImplies Eq223 Eq137 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_40 : ¬ FinImplies Eq223 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_41 : ¬ FinImplies Eq223 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_42 : ¬ FinImplies Eq223 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_43 : ¬ FinImplies Eq223 Eq165 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_44 : ¬ FinImplies Eq223 Eq166 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_45 : FinImplies Eq223 Eq202 := ((atomic_223_24.toFin.trans atomic_24_210.toFin).trans atomic_210_202.toFin)
theorem q_53_46 : FinImplies Eq223 Eq204 := (atomic_223_24.toFin.trans atomic_24_204.toFin)
theorem q_53_47 : ¬ FinImplies Eq223 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_48 : FinImplies Eq223 Eq207 := (atomic_223_24.toFin.trans atomic_24_207.toFin)
theorem q_53_49 : ¬ FinImplies Eq223 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_50 : FinImplies Eq223 Eq210 := (atomic_223_24.toFin.trans atomic_24_210.toFin)
theorem q_53_51 : FinImplies Eq223 Eq217 := (atomic_223_30.toFin.trans atomic_30_217.toFin)
theorem q_53_52 : FinImplies Eq223 Eq220 := (atomic_223_30.toFin.trans atomic_30_220.toFin)
theorem q_53_53 : FinImplies Eq223 Eq223 := fun _ _ _ h => h
theorem q_53_54 : ¬ FinImplies Eq223 Eq227 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_55 : FinImplies Eq223 Eq230 := (atomic_223_30.toFin.trans atomic_30_230.toFin)
theorem q_53_56 : ¬ FinImplies Eq223 Eq237 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_57 : ¬ FinImplies Eq223 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_58 : ¬ FinImplies Eq223 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_59 : ¬ FinImplies Eq223 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_60 : ¬ FinImplies Eq223 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_61 : ¬ FinImplies Eq223 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_62 : ¬ FinImplies Eq223 Eq269 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_63 : ¬ FinImplies Eq223 Eq270 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_64 : ¬ FinImplies Eq223 Eq272 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_65 : FinImplies Eq223 Eq306 := ((atomic_223_24.toFin.trans atomic_24_308.toFin).trans atomic_308_306.toFin)
theorem q_53_66 : ¬ FinImplies Eq223 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_67 : FinImplies Eq223 Eq308 := (atomic_223_24.toFin.trans atomic_24_308.toFin)
theorem q_53_68 : ¬ FinImplies Eq223 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_69 : ¬ FinImplies Eq223 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_70 : FinImplies Eq223 Eq311 := atomic_223_311.toFin
theorem q_53_71 : ¬ FinImplies Eq223 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_72 : ¬ FinImplies Eq223 Eq313 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_73 : ¬ FinImplies Eq223 Eq314 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_74 : ¬ FinImplies Eq223 Eq317 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_75 : FinImplies Eq223 Eq322 := (atomic_223_24.toFin.trans atomic_24_322.toFin)
theorem q_53_76 : ¬ FinImplies Eq223 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_77 : ¬ FinImplies Eq223 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_78 : ¬ FinImplies Eq223 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_79 : ¬ FinImplies Eq223 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_80 : ¬ FinImplies Eq223 Eq331 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_81 : ¬ FinImplies Eq223 Eq332 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_82 : ¬ FinImplies Eq223 Eq334 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_83 : ¬ FinImplies Eq223 Eq335 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_84 : ¬ FinImplies Eq223 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_85 : ¬ FinImplies Eq223 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_86 : ¬ FinImplies Eq223 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_87 : ¬ FinImplies Eq223 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_88 : ¬ FinImplies Eq223 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_89 : ¬ FinImplies Eq223 Eq363 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_90 : ¬ FinImplies Eq223 Eq364 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_91 : ¬ FinImplies Eq223 Eq365 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_92 : ¬ FinImplies Eq223 Eq366 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_93 : ¬ FinImplies Eq223 Eq367 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_94 : ¬ FinImplies Eq223 Eq369 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_95 : ¬ FinImplies Eq223 Eq370 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_53_96 : ¬ FinImplies Eq223 Eq371 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_97 : ¬ FinImplies Eq223 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_98 : ¬ FinImplies Eq223 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_99 : ¬ FinImplies Eq223 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_100 : ¬ FinImplies Eq223 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_101 : ¬ FinImplies Eq223 Eq383 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_102 : ¬ FinImplies Eq223 Eq384 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_53_103 : ¬ FinImplies Eq223 Eq394 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq223 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_0 : FinImplies Eq227 Eq0 := (((atomic_227_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_54_1 : ¬ FinImplies Eq227 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_2 : FinImplies Eq227 Eq2 := atomic_227_2.toFin
theorem q_54_3 : ¬ FinImplies Eq227 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_4 : ¬ FinImplies Eq227 Eq4 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_5 : FinImplies Eq227 Eq7 := (atomic_227_2.toFin.trans atomic_2_7.toFin)
theorem q_54_6 : ¬ FinImplies Eq227 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_7 : ¬ FinImplies Eq227 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_8 : ¬ FinImplies Eq227 Eq12 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_9 : ¬ FinImplies Eq227 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_10 : ¬ FinImplies Eq227 Eq15 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq227 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_54_11 : FinImplies Eq227 Eq22 := (atomic_227_2.toFin.trans atomic_2_22.toFin)
theorem q_54_12 : ¬ FinImplies Eq227 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_13 : ¬ FinImplies Eq227 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_14 : ¬ FinImplies Eq227 Eq27 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_15 : ¬ FinImplies Eq227 Eq30 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_16 : ¬ FinImplies Eq227 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_17 : ¬ FinImplies Eq227 Eq38 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_18 : ¬ FinImplies Eq227 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_19 : ¬ FinImplies Eq227 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_20 : ¬ FinImplies Eq227 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_21 : FinImplies Eq227 Eq46 := (atomic_227_2.toFin.trans atomic_2_46.toFin)
theorem q_54_22 : ¬ FinImplies Eq227 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_23 : ¬ FinImplies Eq227 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_24 : ¬ FinImplies Eq227 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_25 : ¬ FinImplies Eq227 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_26 : ¬ FinImplies Eq227 Eq54 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq227 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_54_27 : ¬ FinImplies Eq227 Eq61 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_28 : ¬ FinImplies Eq227 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_29 : ¬ FinImplies Eq227 Eq64 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_30 : ¬ FinImplies Eq227 Eq71 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq227 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_54_31 : ¬ FinImplies Eq227 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_32 : ¬ FinImplies Eq227 Eq74 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_33 : ¬ FinImplies Eq227 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_34 : ¬ FinImplies Eq227 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_35 : ¬ FinImplies Eq227 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_36 : ¬ FinImplies Eq227 Eq116 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_37 : ¬ FinImplies Eq227 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_38 : ¬ FinImplies Eq227 Eq123 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_39 : ¬ FinImplies Eq227 Eq137 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_40 : ¬ FinImplies Eq227 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_41 : ¬ FinImplies Eq227 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_42 : ¬ FinImplies Eq227 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_43 : ¬ FinImplies Eq227 Eq165 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_44 : ¬ FinImplies Eq227 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_45 : FinImplies Eq227 Eq202 := ((atomic_227_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_54_46 : ¬ FinImplies Eq227 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_47 : ¬ FinImplies Eq227 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_48 : ¬ FinImplies Eq227 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_49 : ¬ FinImplies Eq227 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_50 : ¬ FinImplies Eq227 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_51 : ¬ FinImplies Eq227 Eq217 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_52 : ¬ FinImplies Eq227 Eq220 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq227 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_54_53 : ¬ FinImplies Eq227 Eq223 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_54 : FinImplies Eq227 Eq227 := fun _ _ _ h => h
theorem q_54_55 : ¬ FinImplies Eq227 Eq230 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_56 : ¬ FinImplies Eq227 Eq237 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_57 : ¬ FinImplies Eq227 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_58 : ¬ FinImplies Eq227 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_59 : ¬ FinImplies Eq227 Eq262 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq227 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_54_60 : ¬ FinImplies Eq227 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_61 : ¬ FinImplies Eq227 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_62 : ¬ FinImplies Eq227 Eq269 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_63 : ¬ FinImplies Eq227 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_64 : ¬ FinImplies Eq227 Eq272 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq227 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_54_65 : FinImplies Eq227 Eq306 := ((atomic_227_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_54_66 : ¬ FinImplies Eq227 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_67 : ¬ FinImplies Eq227 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_68 : ¬ FinImplies Eq227 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_69 : ¬ FinImplies Eq227 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_70 : ¬ FinImplies Eq227 Eq311 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_71 : ¬ FinImplies Eq227 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_72 : ¬ FinImplies Eq227 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_73 : ¬ FinImplies Eq227 Eq314 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq227 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_54_74 : ¬ FinImplies Eq227 Eq317 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_75 : ¬ FinImplies Eq227 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_76 : ¬ FinImplies Eq227 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_77 : FinImplies Eq227 Eq325 := (atomic_227_2.toFin.trans atomic_2_325.toFin)
theorem q_54_78 : ¬ FinImplies Eq227 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_79 : ¬ FinImplies Eq227 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_80 : ¬ FinImplies Eq227 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_81 : ¬ FinImplies Eq227 Eq332 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_82 : ¬ FinImplies Eq227 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_83 : ¬ FinImplies Eq227 Eq335 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_84 : FinImplies Eq227 Eq358 := ((atomic_227_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_54_85 : ¬ FinImplies Eq227 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_86 : ¬ FinImplies Eq227 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_87 : ¬ FinImplies Eq227 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_88 : ¬ FinImplies Eq227 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_89 : ¬ FinImplies Eq227 Eq363 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_90 : ¬ FinImplies Eq227 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_91 : ¬ FinImplies Eq227 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_92 : ¬ FinImplies Eq227 Eq366 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_93 : ¬ FinImplies Eq227 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_94 : ¬ FinImplies Eq227 Eq369 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_95 : ¬ FinImplies Eq227 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_54_96 : ¬ FinImplies Eq227 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_97 : FinImplies Eq227 Eq374 := (atomic_227_2.toFin.trans atomic_2_374.toFin)
theorem q_54_98 : ¬ FinImplies Eq227 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_99 : ¬ FinImplies Eq227 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_100 : ¬ FinImplies Eq227 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_101 : ¬ FinImplies Eq227 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_102 : ¬ FinImplies Eq227 Eq384 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_54_103 : ¬ FinImplies Eq227 Eq394 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq227 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_0 : FinImplies Eq230 Eq0 := (atomic_230_202.toFin.trans atomic_202_0.toFin)
theorem q_55_1 : ¬ FinImplies Eq230 Eq1 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_2 : ¬ FinImplies Eq230 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_3 : ¬ FinImplies Eq230 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_4 : ¬ FinImplies Eq230 Eq4 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_5 : ¬ FinImplies Eq230 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_6 : ¬ FinImplies Eq230 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_7 : ¬ FinImplies Eq230 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_8 : ¬ FinImplies Eq230 Eq12 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_9 : ¬ FinImplies Eq230 Eq13 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_10 : ¬ FinImplies Eq230 Eq15 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_11 : ¬ FinImplies Eq230 Eq22 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq230 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_12 : ¬ FinImplies Eq230 Eq24 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq230 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_13 : ¬ FinImplies Eq230 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_14 : ¬ FinImplies Eq230 Eq27 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_15 : ¬ FinImplies Eq230 Eq30 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_16 : ¬ FinImplies Eq230 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_17 : ¬ FinImplies Eq230 Eq38 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_18 : ¬ FinImplies Eq230 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_19 : ¬ FinImplies Eq230 Eq40 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_20 : ¬ FinImplies Eq230 Eq42 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_21 : ¬ FinImplies Eq230 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_22 : ¬ FinImplies Eq230 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_23 : ¬ FinImplies Eq230 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_24 : ¬ FinImplies Eq230 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_25 : ¬ FinImplies Eq230 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_26 : ¬ FinImplies Eq230 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_27 : ¬ FinImplies Eq230 Eq61 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_28 : ¬ FinImplies Eq230 Eq62 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_29 : ¬ FinImplies Eq230 Eq64 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_30 : ¬ FinImplies Eq230 Eq71 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_31 : ¬ FinImplies Eq230 Eq72 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_32 : ¬ FinImplies Eq230 Eq74 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_33 : ¬ FinImplies Eq230 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_34 : ¬ FinImplies Eq230 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_35 : ¬ FinImplies Eq230 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_36 : ¬ FinImplies Eq230 Eq116 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_37 : ¬ FinImplies Eq230 Eq117 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_38 : ¬ FinImplies Eq230 Eq123 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_39 : ¬ FinImplies Eq230 Eq137 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_40 : ¬ FinImplies Eq230 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_41 : ¬ FinImplies Eq230 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_42 : ¬ FinImplies Eq230 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_43 : ¬ FinImplies Eq230 Eq165 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_44 : ¬ FinImplies Eq230 Eq166 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_45 : FinImplies Eq230 Eq202 := atomic_230_202.toFin
theorem q_55_46 : ¬ FinImplies Eq230 Eq204 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq230 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_47 : ¬ FinImplies Eq230 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_48 : ¬ FinImplies Eq230 Eq207 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_49 : ¬ FinImplies Eq230 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_50 : ¬ FinImplies Eq230 Eq210 := by
  intro h; have hb := @h 5 model26Magma model26_isShelf model26_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_51 : ¬ FinImplies Eq230 Eq217 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq230 ⟨0, by decide⟩ ⟨3, by decide⟩; exact absurd hb (by decide)
theorem q_55_52 : ¬ FinImplies Eq230 Eq220 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_53 : ¬ FinImplies Eq230 Eq223 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq230 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_54 : ¬ FinImplies Eq230 Eq227 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_55 : FinImplies Eq230 Eq230 := fun _ _ _ h => h
theorem q_55_56 : ¬ FinImplies Eq230 Eq237 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_57 : ¬ FinImplies Eq230 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_58 : ¬ FinImplies Eq230 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_59 : ¬ FinImplies Eq230 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_60 : ¬ FinImplies Eq230 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_61 : ¬ FinImplies Eq230 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_62 : ¬ FinImplies Eq230 Eq269 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_63 : ¬ FinImplies Eq230 Eq270 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_64 : ¬ FinImplies Eq230 Eq272 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_65 : ¬ FinImplies Eq230 Eq306 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq230 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_66 : ¬ FinImplies Eq230 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_67 : ¬ FinImplies Eq230 Eq308 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq230 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_68 : ¬ FinImplies Eq230 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_69 : ¬ FinImplies Eq230 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_70 : ¬ FinImplies Eq230 Eq311 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq230 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_71 : ¬ FinImplies Eq230 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_72 : ¬ FinImplies Eq230 Eq313 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_73 : ¬ FinImplies Eq230 Eq314 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_74 : ¬ FinImplies Eq230 Eq317 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_75 : ¬ FinImplies Eq230 Eq322 := by
  intro h; have hb := @h 4 model16Magma model16_isShelf model16_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_76 : ¬ FinImplies Eq230 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_77 : ¬ FinImplies Eq230 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_78 : ¬ FinImplies Eq230 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_79 : ¬ FinImplies Eq230 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_80 : ¬ FinImplies Eq230 Eq331 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_81 : ¬ FinImplies Eq230 Eq332 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_82 : ¬ FinImplies Eq230 Eq334 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_83 : ¬ FinImplies Eq230 Eq335 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_84 : ¬ FinImplies Eq230 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_85 : ¬ FinImplies Eq230 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_86 : ¬ FinImplies Eq230 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_87 : ¬ FinImplies Eq230 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_88 : ¬ FinImplies Eq230 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_89 : ¬ FinImplies Eq230 Eq363 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_90 : ¬ FinImplies Eq230 Eq364 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_91 : ¬ FinImplies Eq230 Eq365 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_92 : ¬ FinImplies Eq230 Eq366 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_93 : ¬ FinImplies Eq230 Eq367 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_94 : ¬ FinImplies Eq230 Eq369 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_95 : ¬ FinImplies Eq230 Eq370 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_55_96 : ¬ FinImplies Eq230 Eq371 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_97 : ¬ FinImplies Eq230 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_98 : ¬ FinImplies Eq230 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_99 : ¬ FinImplies Eq230 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_100 : ¬ FinImplies Eq230 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_101 : ¬ FinImplies Eq230 Eq383 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_102 : ¬ FinImplies Eq230 Eq384 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_55_103 : ¬ FinImplies Eq230 Eq394 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq230 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_49 (cj : Fin 104) : Bool :=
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

def qRowBool_50 (cj : Fin 104) : Bool :=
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

def qRowBool_51 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_52 (cj : Fin 104) : Bool :=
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

def qRowBool_53 (cj : Fin 104) : Bool :=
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
                true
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
                false
          else
            if cj.val < 56 then
              true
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
                true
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

def qRowBool_54 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_55 (cj : Fin 104) : Bool :=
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
              true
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

end

end SelfDistributive.QuotientMatrix
