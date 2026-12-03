module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 02 (classes 14..20, 728 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_14_0 : FinImplies Eq27 Eq0 := (((atomic_27_165.toFin.trans atomic_165_363.toFin).trans atomic_363_358.toFin).trans atomic_358_0.toFin)
theorem q_14_1 : ¬ FinImplies Eq27 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_2 : FinImplies Eq27 Eq2 := (atomic_27_259.toFin.trans atomic_259_2.toFin)
theorem q_14_3 : ¬ FinImplies Eq27 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_4 : ¬ FinImplies Eq27 Eq4 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_5 : FinImplies Eq27 Eq7 := ((atomic_27_165.toFin.trans atomic_165_103.toFin).trans atomic_103_7.toFin)
theorem q_14_6 : ¬ FinImplies Eq27 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_7 : ¬ FinImplies Eq27 Eq9 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_8 : ¬ FinImplies Eq27 Eq12 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_9 : ¬ FinImplies Eq27 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_10 : ¬ FinImplies Eq27 Eq15 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_11 : FinImplies Eq27 Eq22 := ((atomic_27_217.toFin.trans atomic_217_207.toFin).trans atomic_207_22.toFin)
theorem q_14_12 : ¬ FinImplies Eq27 Eq24 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_13 : ¬ FinImplies Eq27 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_14 : FinImplies Eq27 Eq27 := fun _ _ _ h => h
theorem q_14_15 : ¬ FinImplies Eq27 Eq30 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_16 : ¬ FinImplies Eq27 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_17 : ¬ FinImplies Eq27 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_18 : ¬ FinImplies Eq27 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_19 : ¬ FinImplies Eq27 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_20 : ¬ FinImplies Eq27 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_21 : FinImplies Eq27 Eq46 := ((atomic_27_259.toFin.trans atomic_259_2.toFin).trans atomic_2_46.toFin)
theorem q_14_22 : ¬ FinImplies Eq27 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_23 : ¬ FinImplies Eq27 Eq48 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_24 : ¬ FinImplies Eq27 Eq51 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_25 : ¬ FinImplies Eq27 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_26 : ¬ FinImplies Eq27 Eq54 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_27 : ¬ FinImplies Eq27 Eq61 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_28 : ¬ FinImplies Eq27 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_29 : ¬ FinImplies Eq27 Eq64 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_30 : ¬ FinImplies Eq27 Eq71 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_31 : ¬ FinImplies Eq27 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_32 : ¬ FinImplies Eq27 Eq74 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_33 : ¬ FinImplies Eq27 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_34 : ¬ FinImplies Eq27 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_35 : FinImplies Eq27 Eq103 := (atomic_27_165.toFin.trans atomic_165_103.toFin)
theorem q_14_36 : ¬ FinImplies Eq27 Eq116 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_37 : ¬ FinImplies Eq27 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_38 : ¬ FinImplies Eq27 Eq123 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_39 : ¬ FinImplies Eq27 Eq137 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_14_40 : ¬ FinImplies Eq27 Eq158 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_41 : ¬ FinImplies Eq27 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_42 : ¬ FinImplies Eq27 Eq161 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_43 : FinImplies Eq27 Eq165 := atomic_27_165.toFin
theorem q_14_44 : ¬ FinImplies Eq27 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_45 : FinImplies Eq27 Eq202 := (((atomic_27_217.toFin.trans atomic_217_207.toFin).trans atomic_207_22.toFin).trans atomic_22_202.toFin)
theorem q_14_46 : ¬ FinImplies Eq27 Eq204 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_47 : ¬ FinImplies Eq27 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_48 : FinImplies Eq27 Eq207 := (atomic_27_217.toFin.trans atomic_217_207.toFin)
theorem q_14_49 : ¬ FinImplies Eq27 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_50 : ¬ FinImplies Eq27 Eq210 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_51 : FinImplies Eq27 Eq217 := atomic_27_217.toFin
theorem q_14_52 : ¬ FinImplies Eq27 Eq220 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_53 : ¬ FinImplies Eq27 Eq223 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_54 : ¬ FinImplies Eq27 Eq227 := by
  intro h; have hb := @h 5 model27Magma model27_isShelf model27_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_55 : ¬ FinImplies Eq27 Eq230 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_56 : ¬ FinImplies Eq27 Eq237 := by
  intro h; have hb := @h 5 model27Magma model27_isShelf model27_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_57 : ¬ FinImplies Eq27 Eq256 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_58 : FinImplies Eq27 Eq259 := atomic_27_259.toFin
theorem q_14_59 : ¬ FinImplies Eq27 Eq262 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_60 : ¬ FinImplies Eq27 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_61 : ¬ FinImplies Eq27 Eq265 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_62 : FinImplies Eq27 Eq269 := atomic_27_269.toFin
theorem q_14_63 : ¬ FinImplies Eq27 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_64 : ¬ FinImplies Eq27 Eq272 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_65 : FinImplies Eq27 Eq306 := ((atomic_27_332.toFin.trans atomic_332_325.toFin).trans atomic_325_306.toFin)
theorem q_14_66 : ¬ FinImplies Eq27 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_67 : ¬ FinImplies Eq27 Eq308 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_68 : ¬ FinImplies Eq27 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_69 : ¬ FinImplies Eq27 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_70 : ¬ FinImplies Eq27 Eq311 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_71 : ¬ FinImplies Eq27 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_72 : ¬ FinImplies Eq27 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_73 : ¬ FinImplies Eq27 Eq314 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_74 : ¬ FinImplies Eq27 Eq317 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_75 : ¬ FinImplies Eq27 Eq322 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_14_76 : ¬ FinImplies Eq27 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_77 : FinImplies Eq27 Eq325 := (atomic_27_332.toFin.trans atomic_332_325.toFin)
theorem q_14_78 : ¬ FinImplies Eq27 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_79 : ¬ FinImplies Eq27 Eq328 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_80 : ¬ FinImplies Eq27 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_81 : FinImplies Eq27 Eq332 := atomic_27_332.toFin
theorem q_14_82 : ¬ FinImplies Eq27 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_83 : ¬ FinImplies Eq27 Eq335 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_14_84 : FinImplies Eq27 Eq358 := ((atomic_27_165.toFin.trans atomic_165_363.toFin).trans atomic_363_358.toFin)
theorem q_14_85 : ¬ FinImplies Eq27 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_86 : ¬ FinImplies Eq27 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_87 : ¬ FinImplies Eq27 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_88 : ¬ FinImplies Eq27 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_89 : FinImplies Eq27 Eq363 := (atomic_27_165.toFin.trans atomic_165_363.toFin)
theorem q_14_90 : ¬ FinImplies Eq27 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_91 : ¬ FinImplies Eq27 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_92 : ¬ FinImplies Eq27 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_93 : ¬ FinImplies Eq27 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_94 : ¬ FinImplies Eq27 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_95 : ¬ FinImplies Eq27 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_14_96 : ¬ FinImplies Eq27 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_97 : FinImplies Eq27 Eq374 := (atomic_27_332.toFin.trans atomic_332_374.toFin)
theorem q_14_98 : ¬ FinImplies Eq27 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_14_99 : ¬ FinImplies Eq27 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_100 : ¬ FinImplies Eq27 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq27 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_14_101 : ¬ FinImplies Eq27 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_14_102 : FinImplies Eq27 Eq384 := (atomic_27_165.toFin.trans atomic_165_384.toFin)
theorem q_14_103 : ¬ FinImplies Eq27 Eq394 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq27 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_15_0 : FinImplies Eq30 Eq0 := ((atomic_30_210.toFin.trans atomic_210_202.toFin).trans atomic_202_0.toFin)
theorem q_15_1 : ¬ FinImplies Eq30 Eq1 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_2 : ¬ FinImplies Eq30 Eq2 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_3 : ¬ FinImplies Eq30 Eq3 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_4 : ¬ FinImplies Eq30 Eq4 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_5 : ¬ FinImplies Eq30 Eq7 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_6 : ¬ FinImplies Eq30 Eq8 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_7 : ¬ FinImplies Eq30 Eq9 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_8 : ¬ FinImplies Eq30 Eq12 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_9 : ¬ FinImplies Eq30 Eq13 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_10 : ¬ FinImplies Eq30 Eq15 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_11 : FinImplies Eq30 Eq22 := (atomic_30_220.toFin.trans atomic_220_22.toFin)
theorem q_15_12 : ¬ FinImplies Eq30 Eq24 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq30 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_13 : ¬ FinImplies Eq30 Eq25 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_14 : ¬ FinImplies Eq30 Eq27 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_15 : FinImplies Eq30 Eq30 := fun _ _ _ h => h
theorem q_15_16 : ¬ FinImplies Eq30 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_17 : ¬ FinImplies Eq30 Eq38 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_18 : ¬ FinImplies Eq30 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_19 : ¬ FinImplies Eq30 Eq40 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_20 : ¬ FinImplies Eq30 Eq42 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_21 : ¬ FinImplies Eq30 Eq46 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_22 : ¬ FinImplies Eq30 Eq47 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_23 : ¬ FinImplies Eq30 Eq48 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_24 : ¬ FinImplies Eq30 Eq51 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_25 : ¬ FinImplies Eq30 Eq52 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_26 : ¬ FinImplies Eq30 Eq54 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_27 : ¬ FinImplies Eq30 Eq61 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_28 : ¬ FinImplies Eq30 Eq62 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_29 : ¬ FinImplies Eq30 Eq64 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_30 : ¬ FinImplies Eq30 Eq71 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_31 : ¬ FinImplies Eq30 Eq72 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_32 : ¬ FinImplies Eq30 Eq74 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_33 : ¬ FinImplies Eq30 Eq100 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_34 : ¬ FinImplies Eq30 Eq101 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_35 : ¬ FinImplies Eq30 Eq103 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_36 : ¬ FinImplies Eq30 Eq116 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_37 : ¬ FinImplies Eq30 Eq117 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_38 : ¬ FinImplies Eq30 Eq123 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_39 : ¬ FinImplies Eq30 Eq137 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_40 : ¬ FinImplies Eq30 Eq158 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_41 : ¬ FinImplies Eq30 Eq160 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_42 : ¬ FinImplies Eq30 Eq161 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_43 : ¬ FinImplies Eq30 Eq165 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_44 : ¬ FinImplies Eq30 Eq166 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_45 : FinImplies Eq30 Eq202 := (atomic_30_210.toFin.trans atomic_210_202.toFin)
theorem q_15_46 : ¬ FinImplies Eq30 Eq204 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq30 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_47 : ¬ FinImplies Eq30 Eq205 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_48 : FinImplies Eq30 Eq207 := (atomic_30_217.toFin.trans atomic_217_207.toFin)
theorem q_15_49 : ¬ FinImplies Eq30 Eq208 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_50 : FinImplies Eq30 Eq210 := atomic_30_210.toFin
theorem q_15_51 : FinImplies Eq30 Eq217 := atomic_30_217.toFin
theorem q_15_52 : FinImplies Eq30 Eq220 := atomic_30_220.toFin
theorem q_15_53 : ¬ FinImplies Eq30 Eq223 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq30 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_54 : ¬ FinImplies Eq30 Eq227 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_55 : FinImplies Eq30 Eq230 := atomic_30_230.toFin
theorem q_15_56 : ¬ FinImplies Eq30 Eq237 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_57 : ¬ FinImplies Eq30 Eq256 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_58 : ¬ FinImplies Eq30 Eq259 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_59 : ¬ FinImplies Eq30 Eq262 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_60 : ¬ FinImplies Eq30 Eq263 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_61 : ¬ FinImplies Eq30 Eq265 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_62 : ¬ FinImplies Eq30 Eq269 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_63 : ¬ FinImplies Eq30 Eq270 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_64 : ¬ FinImplies Eq30 Eq272 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_65 : FinImplies Eq30 Eq306 := (atomic_30_322.toFin.trans atomic_322_306.toFin)
theorem q_15_66 : ¬ FinImplies Eq30 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_67 : ¬ FinImplies Eq30 Eq308 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq30 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_68 : ¬ FinImplies Eq30 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_69 : ¬ FinImplies Eq30 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_70 : ¬ FinImplies Eq30 Eq311 := by
  intro h; have hb := @h 3 model14Magma model14_isShelf model14_sat_Eq30 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_71 : ¬ FinImplies Eq30 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_72 : ¬ FinImplies Eq30 Eq313 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_73 : ¬ FinImplies Eq30 Eq314 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_74 : ¬ FinImplies Eq30 Eq317 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_75 : FinImplies Eq30 Eq322 := atomic_30_322.toFin
theorem q_15_76 : ¬ FinImplies Eq30 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_77 : ¬ FinImplies Eq30 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_78 : ¬ FinImplies Eq30 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_79 : ¬ FinImplies Eq30 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_80 : ¬ FinImplies Eq30 Eq331 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_81 : ¬ FinImplies Eq30 Eq332 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_82 : ¬ FinImplies Eq30 Eq334 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_83 : ¬ FinImplies Eq30 Eq335 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_84 : ¬ FinImplies Eq30 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_85 : ¬ FinImplies Eq30 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_86 : ¬ FinImplies Eq30 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_87 : ¬ FinImplies Eq30 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_88 : ¬ FinImplies Eq30 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_89 : ¬ FinImplies Eq30 Eq363 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_90 : ¬ FinImplies Eq30 Eq364 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_91 : ¬ FinImplies Eq30 Eq365 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_92 : ¬ FinImplies Eq30 Eq366 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_93 : ¬ FinImplies Eq30 Eq367 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_94 : ¬ FinImplies Eq30 Eq369 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_95 : ¬ FinImplies Eq30 Eq370 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_15_96 : ¬ FinImplies Eq30 Eq371 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_97 : ¬ FinImplies Eq30 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_98 : ¬ FinImplies Eq30 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_99 : ¬ FinImplies Eq30 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_100 : ¬ FinImplies Eq30 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_101 : ¬ FinImplies Eq30 Eq383 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_102 : ¬ FinImplies Eq30 Eq384 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_15_103 : ¬ FinImplies Eq30 Eq394 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq30 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_0 : FinImplies Eq37 Eq0 := (((atomic_37_328.toFin.trans atomic_328_308.toFin).trans atomic_308_306.toFin).trans atomic_306_0.toFin)
theorem q_16_1 : ¬ FinImplies Eq37 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_2 : ¬ FinImplies Eq37 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_3 : ¬ FinImplies Eq37 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_4 : ¬ FinImplies Eq37 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_5 : ¬ FinImplies Eq37 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_6 : ¬ FinImplies Eq37 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_7 : ¬ FinImplies Eq37 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_8 : ¬ FinImplies Eq37 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_9 : ¬ FinImplies Eq37 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_10 : ¬ FinImplies Eq37 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_11 : ¬ FinImplies Eq37 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_12 : ¬ FinImplies Eq37 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_13 : ¬ FinImplies Eq37 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_14 : ¬ FinImplies Eq37 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_15 : ¬ FinImplies Eq37 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_16 : FinImplies Eq37 Eq37 := fun _ _ _ h => h
theorem q_16_17 : ¬ FinImplies Eq37 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_18 : ¬ FinImplies Eq37 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_19 : ¬ FinImplies Eq37 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_20 : ¬ FinImplies Eq37 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_21 : ¬ FinImplies Eq37 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_22 : ¬ FinImplies Eq37 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_23 : ¬ FinImplies Eq37 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_24 : ¬ FinImplies Eq37 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_25 : ¬ FinImplies Eq37 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_26 : ¬ FinImplies Eq37 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_27 : ¬ FinImplies Eq37 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_28 : ¬ FinImplies Eq37 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_29 : ¬ FinImplies Eq37 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_30 : ¬ FinImplies Eq37 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_31 : ¬ FinImplies Eq37 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_32 : ¬ FinImplies Eq37 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_33 : ¬ FinImplies Eq37 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_34 : ¬ FinImplies Eq37 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_35 : ¬ FinImplies Eq37 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_36 : ¬ FinImplies Eq37 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_37 : ¬ FinImplies Eq37 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_38 : ¬ FinImplies Eq37 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_39 : ¬ FinImplies Eq37 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_40 : ¬ FinImplies Eq37 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_41 : ¬ FinImplies Eq37 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_42 : ¬ FinImplies Eq37 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_43 : ¬ FinImplies Eq37 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_44 : ¬ FinImplies Eq37 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_45 : ¬ FinImplies Eq37 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_46 : ¬ FinImplies Eq37 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_47 : ¬ FinImplies Eq37 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_48 : ¬ FinImplies Eq37 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_49 : ¬ FinImplies Eq37 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_50 : ¬ FinImplies Eq37 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_51 : ¬ FinImplies Eq37 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_52 : ¬ FinImplies Eq37 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_53 : ¬ FinImplies Eq37 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_54 : ¬ FinImplies Eq37 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_55 : ¬ FinImplies Eq37 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_56 : ¬ FinImplies Eq37 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_57 : ¬ FinImplies Eq37 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_58 : ¬ FinImplies Eq37 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_59 : ¬ FinImplies Eq37 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_60 : ¬ FinImplies Eq37 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_61 : ¬ FinImplies Eq37 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_62 : ¬ FinImplies Eq37 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_63 : ¬ FinImplies Eq37 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_64 : ¬ FinImplies Eq37 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq37 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_65 : FinImplies Eq37 Eq306 := ((atomic_37_328.toFin.trans atomic_328_308.toFin).trans atomic_308_306.toFin)
theorem q_16_66 : FinImplies Eq37 Eq307 := ((atomic_37_362.toFin.trans atomic_362_310.toFin).trans atomic_310_307.toFin)
theorem q_16_67 : FinImplies Eq37 Eq308 := (atomic_37_328.toFin.trans atomic_328_308.toFin)
theorem q_16_68 : FinImplies Eq37 Eq309 := ((atomic_37_362.toFin.trans atomic_362_310.toFin).trans atomic_310_309.toFin)
theorem q_16_69 : FinImplies Eq37 Eq310 := (atomic_37_362.toFin.trans atomic_362_310.toFin)
theorem q_16_70 : ¬ FinImplies Eq37 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_71 : ¬ FinImplies Eq37 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_72 : ¬ FinImplies Eq37 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_73 : ¬ FinImplies Eq37 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_74 : ¬ FinImplies Eq37 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_75 : FinImplies Eq37 Eq322 := (atomic_37_328.toFin.trans atomic_328_322.toFin)
theorem q_16_76 : FinImplies Eq37 Eq324 := ((atomic_37_378.toFin.trans atomic_378_326.toFin).trans atomic_326_324.toFin)
theorem q_16_77 : FinImplies Eq37 Eq325 := (atomic_37_328.toFin.trans atomic_328_325.toFin)
theorem q_16_78 : FinImplies Eq37 Eq326 := (atomic_37_378.toFin.trans atomic_378_326.toFin)
theorem q_16_79 : FinImplies Eq37 Eq328 := atomic_37_328.toFin
theorem q_16_80 : ¬ FinImplies Eq37 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_81 : ¬ FinImplies Eq37 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_82 : ¬ FinImplies Eq37 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_83 : ¬ FinImplies Eq37 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_84 : FinImplies Eq37 Eq358 := ((atomic_37_328.toFin.trans atomic_328_325.toFin).trans atomic_325_358.toFin)
theorem q_16_85 : FinImplies Eq37 Eq359 := (atomic_37_362.toFin.trans atomic_362_359.toFin)
theorem q_16_86 : FinImplies Eq37 Eq360 := (atomic_37_362.toFin.trans atomic_362_360.toFin)
theorem q_16_87 : FinImplies Eq37 Eq361 := (atomic_37_362.toFin.trans atomic_362_361.toFin)
theorem q_16_88 : FinImplies Eq37 Eq362 := atomic_37_362.toFin
theorem q_16_89 : ¬ FinImplies Eq37 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_90 : ¬ FinImplies Eq37 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_91 : ¬ FinImplies Eq37 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_92 : ¬ FinImplies Eq37 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_93 : ¬ FinImplies Eq37 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_94 : ¬ FinImplies Eq37 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_95 : ¬ FinImplies Eq37 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_96 : ¬ FinImplies Eq37 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_16_97 : FinImplies Eq37 Eq374 := ((atomic_37_328.toFin.trans atomic_328_380.toFin).trans atomic_380_374.toFin)
theorem q_16_98 : FinImplies Eq37 Eq377 := (atomic_37_378.toFin.trans atomic_378_377.toFin)
theorem q_16_99 : FinImplies Eq37 Eq378 := atomic_37_378.toFin
theorem q_16_100 : FinImplies Eq37 Eq380 := (atomic_37_328.toFin.trans atomic_328_380.toFin)
theorem q_16_101 : ¬ FinImplies Eq37 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_102 : ¬ FinImplies Eq37 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_16_103 : ¬ FinImplies Eq37 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq37 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_0 : FinImplies Eq38 Eq0 := (((atomic_38_369.toFin.trans atomic_369_360.toFin).trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_17_1 : ¬ FinImplies Eq38 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_2 : ¬ FinImplies Eq38 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_3 : ¬ FinImplies Eq38 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_4 : ¬ FinImplies Eq38 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_5 : ¬ FinImplies Eq38 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_6 : ¬ FinImplies Eq38 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_7 : ¬ FinImplies Eq38 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_8 : ¬ FinImplies Eq38 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_9 : ¬ FinImplies Eq38 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_10 : ¬ FinImplies Eq38 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_11 : ¬ FinImplies Eq38 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_12 : ¬ FinImplies Eq38 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_13 : ¬ FinImplies Eq38 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_14 : ¬ FinImplies Eq38 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_15 : ¬ FinImplies Eq38 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_16 : ¬ FinImplies Eq38 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_17 : FinImplies Eq38 Eq38 := fun _ _ _ h => h
theorem q_17_18 : ¬ FinImplies Eq38 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_19 : ¬ FinImplies Eq38 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_20 : ¬ FinImplies Eq38 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_21 : ¬ FinImplies Eq38 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_22 : ¬ FinImplies Eq38 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_23 : ¬ FinImplies Eq38 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_24 : ¬ FinImplies Eq38 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_25 : ¬ FinImplies Eq38 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_26 : ¬ FinImplies Eq38 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_27 : ¬ FinImplies Eq38 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_28 : ¬ FinImplies Eq38 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_29 : ¬ FinImplies Eq38 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_30 : ¬ FinImplies Eq38 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_31 : ¬ FinImplies Eq38 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_32 : ¬ FinImplies Eq38 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_33 : ¬ FinImplies Eq38 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_34 : ¬ FinImplies Eq38 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_35 : ¬ FinImplies Eq38 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_36 : ¬ FinImplies Eq38 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_37 : ¬ FinImplies Eq38 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_38 : ¬ FinImplies Eq38 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_39 : ¬ FinImplies Eq38 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_40 : ¬ FinImplies Eq38 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_41 : ¬ FinImplies Eq38 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_42 : ¬ FinImplies Eq38 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_43 : ¬ FinImplies Eq38 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_44 : ¬ FinImplies Eq38 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_45 : ¬ FinImplies Eq38 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_46 : ¬ FinImplies Eq38 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_47 : ¬ FinImplies Eq38 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_48 : ¬ FinImplies Eq38 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_49 : ¬ FinImplies Eq38 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_50 : ¬ FinImplies Eq38 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_51 : ¬ FinImplies Eq38 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_52 : ¬ FinImplies Eq38 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_53 : ¬ FinImplies Eq38 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_54 : ¬ FinImplies Eq38 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_55 : ¬ FinImplies Eq38 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_56 : ¬ FinImplies Eq38 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_57 : ¬ FinImplies Eq38 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_58 : ¬ FinImplies Eq38 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_59 : ¬ FinImplies Eq38 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_60 : ¬ FinImplies Eq38 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_61 : ¬ FinImplies Eq38 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_62 : ¬ FinImplies Eq38 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_63 : ¬ FinImplies Eq38 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_64 : ¬ FinImplies Eq38 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq38 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_65 : ¬ FinImplies Eq38 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_66 : ¬ FinImplies Eq38 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_67 : ¬ FinImplies Eq38 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_68 : ¬ FinImplies Eq38 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_69 : ¬ FinImplies Eq38 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_70 : ¬ FinImplies Eq38 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_71 : ¬ FinImplies Eq38 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_72 : ¬ FinImplies Eq38 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_73 : ¬ FinImplies Eq38 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_74 : ¬ FinImplies Eq38 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_75 : ¬ FinImplies Eq38 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_76 : ¬ FinImplies Eq38 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_77 : ¬ FinImplies Eq38 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_78 : ¬ FinImplies Eq38 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_79 : ¬ FinImplies Eq38 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_80 : ¬ FinImplies Eq38 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_81 : ¬ FinImplies Eq38 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_82 : ¬ FinImplies Eq38 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_83 : ¬ FinImplies Eq38 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_84 : FinImplies Eq38 Eq358 := ((atomic_38_369.toFin.trans atomic_369_360.toFin).trans atomic_360_358.toFin)
theorem q_17_85 : ¬ FinImplies Eq38 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_86 : FinImplies Eq38 Eq360 := (atomic_38_369.toFin.trans atomic_369_360.toFin)
theorem q_17_87 : ¬ FinImplies Eq38 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_88 : ¬ FinImplies Eq38 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_89 : FinImplies Eq38 Eq363 := (atomic_38_369.toFin.trans atomic_369_363.toFin)
theorem q_17_90 : ¬ FinImplies Eq38 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_91 : ¬ FinImplies Eq38 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_92 : FinImplies Eq38 Eq366 := (atomic_38_369.toFin.trans atomic_369_366.toFin)
theorem q_17_93 : ¬ FinImplies Eq38 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_94 : FinImplies Eq38 Eq369 := atomic_38_369.toFin
theorem q_17_95 : ¬ FinImplies Eq38 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_17_96 : ¬ FinImplies Eq38 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_97 : FinImplies Eq38 Eq374 := (atomic_38_380.toFin.trans atomic_380_374.toFin)
theorem q_17_98 : FinImplies Eq38 Eq377 := (atomic_38_380.toFin.trans atomic_380_377.toFin)
theorem q_17_99 : ¬ FinImplies Eq38 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_100 : FinImplies Eq38 Eq380 := atomic_38_380.toFin
theorem q_17_101 : ¬ FinImplies Eq38 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq38 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_17_102 : FinImplies Eq38 Eq384 := (atomic_38_394.toFin.trans atomic_394_384.toFin)
theorem q_17_103 : FinImplies Eq38 Eq394 := atomic_38_394.toFin
theorem q_18_0 : FinImplies Eq39 Eq0 := ((atomic_39_312.toFin.trans atomic_312_306.toFin).trans atomic_306_0.toFin)
theorem q_18_1 : ¬ FinImplies Eq39 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_2 : ¬ FinImplies Eq39 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_3 : ¬ FinImplies Eq39 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_4 : ¬ FinImplies Eq39 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_5 : ¬ FinImplies Eq39 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_6 : ¬ FinImplies Eq39 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_7 : ¬ FinImplies Eq39 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_8 : ¬ FinImplies Eq39 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_9 : ¬ FinImplies Eq39 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_10 : ¬ FinImplies Eq39 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_11 : ¬ FinImplies Eq39 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_12 : ¬ FinImplies Eq39 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_13 : ¬ FinImplies Eq39 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_14 : ¬ FinImplies Eq39 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_15 : ¬ FinImplies Eq39 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_16 : ¬ FinImplies Eq39 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_17 : ¬ FinImplies Eq39 Eq38 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_18 : FinImplies Eq39 Eq39 := fun _ _ _ h => h
theorem q_18_19 : ¬ FinImplies Eq39 Eq40 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_20 : ¬ FinImplies Eq39 Eq42 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_21 : ¬ FinImplies Eq39 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_22 : ¬ FinImplies Eq39 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_23 : ¬ FinImplies Eq39 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_24 : ¬ FinImplies Eq39 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_25 : ¬ FinImplies Eq39 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_26 : ¬ FinImplies Eq39 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_27 : ¬ FinImplies Eq39 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_28 : ¬ FinImplies Eq39 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_29 : ¬ FinImplies Eq39 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_30 : ¬ FinImplies Eq39 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_31 : ¬ FinImplies Eq39 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_32 : ¬ FinImplies Eq39 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_33 : ¬ FinImplies Eq39 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_34 : ¬ FinImplies Eq39 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_35 : ¬ FinImplies Eq39 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_36 : ¬ FinImplies Eq39 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_37 : ¬ FinImplies Eq39 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_38 : ¬ FinImplies Eq39 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_39 : ¬ FinImplies Eq39 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_40 : ¬ FinImplies Eq39 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_41 : ¬ FinImplies Eq39 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_42 : ¬ FinImplies Eq39 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_43 : ¬ FinImplies Eq39 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_44 : ¬ FinImplies Eq39 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_45 : ¬ FinImplies Eq39 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_46 : ¬ FinImplies Eq39 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_47 : ¬ FinImplies Eq39 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_48 : ¬ FinImplies Eq39 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_49 : ¬ FinImplies Eq39 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_50 : ¬ FinImplies Eq39 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_51 : ¬ FinImplies Eq39 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_52 : ¬ FinImplies Eq39 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_53 : ¬ FinImplies Eq39 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_54 : ¬ FinImplies Eq39 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_55 : ¬ FinImplies Eq39 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_56 : ¬ FinImplies Eq39 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_57 : ¬ FinImplies Eq39 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_58 : ¬ FinImplies Eq39 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_59 : ¬ FinImplies Eq39 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_60 : ¬ FinImplies Eq39 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_61 : ¬ FinImplies Eq39 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_62 : ¬ FinImplies Eq39 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_63 : ¬ FinImplies Eq39 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_64 : ¬ FinImplies Eq39 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_65 : FinImplies Eq39 Eq306 := (atomic_39_312.toFin.trans atomic_312_306.toFin)
theorem q_18_66 : ¬ FinImplies Eq39 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_67 : FinImplies Eq39 Eq308 := (atomic_39_309.toFin.trans atomic_309_308.toFin)
theorem q_18_68 : FinImplies Eq39 Eq309 := atomic_39_309.toFin
theorem q_18_69 : ¬ FinImplies Eq39 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_70 : FinImplies Eq39 Eq311 := atomic_39_311.toFin
theorem q_18_71 : FinImplies Eq39 Eq312 := atomic_39_312.toFin
theorem q_18_72 : ¬ FinImplies Eq39 Eq313 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_73 : ¬ FinImplies Eq39 Eq314 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_74 : ¬ FinImplies Eq39 Eq317 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_75 : ¬ FinImplies Eq39 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq39 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_76 : ¬ FinImplies Eq39 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_77 : ¬ FinImplies Eq39 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_78 : ¬ FinImplies Eq39 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_79 : ¬ FinImplies Eq39 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_80 : ¬ FinImplies Eq39 Eq331 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_81 : ¬ FinImplies Eq39 Eq332 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_82 : ¬ FinImplies Eq39 Eq334 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_83 : ¬ FinImplies Eq39 Eq335 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_84 : ¬ FinImplies Eq39 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_85 : ¬ FinImplies Eq39 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_86 : ¬ FinImplies Eq39 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_87 : ¬ FinImplies Eq39 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_88 : ¬ FinImplies Eq39 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_89 : ¬ FinImplies Eq39 Eq363 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_90 : ¬ FinImplies Eq39 Eq364 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_91 : ¬ FinImplies Eq39 Eq365 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_92 : ¬ FinImplies Eq39 Eq366 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_93 : ¬ FinImplies Eq39 Eq367 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_94 : ¬ FinImplies Eq39 Eq369 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_95 : ¬ FinImplies Eq39 Eq370 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_18_96 : ¬ FinImplies Eq39 Eq371 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_97 : ¬ FinImplies Eq39 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_98 : ¬ FinImplies Eq39 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_99 : ¬ FinImplies Eq39 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_100 : ¬ FinImplies Eq39 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_101 : ¬ FinImplies Eq39 Eq383 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_102 : ¬ FinImplies Eq39 Eq384 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_18_103 : ¬ FinImplies Eq39 Eq394 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq39 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_19_0 : FinImplies Eq40 Eq0 := ((atomic_40_331.toFin.trans atomic_331_42.toFin).trans atomic_42_0.toFin)
theorem q_19_1 : ¬ FinImplies Eq40 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_19_2 : ¬ FinImplies Eq40 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_19_3 : ¬ FinImplies Eq40 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_4 : ¬ FinImplies Eq40 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_5 : ¬ FinImplies Eq40 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_19_6 : ¬ FinImplies Eq40 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_7 : ¬ FinImplies Eq40 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_8 : ¬ FinImplies Eq40 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_9 : ¬ FinImplies Eq40 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_10 : ¬ FinImplies Eq40 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_11 : ¬ FinImplies Eq40 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_19_12 : ¬ FinImplies Eq40 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_13 : ¬ FinImplies Eq40 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_14 : ¬ FinImplies Eq40 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_15 : ¬ FinImplies Eq40 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_16 : FinImplies Eq40 Eq37 := atomic_40_37.toFin
theorem q_19_17 : FinImplies Eq40 Eq38 := (atomic_40_335.toFin.trans atomic_335_38.toFin)
theorem q_19_18 : FinImplies Eq40 Eq39 := ((((atomic_40_365.toFin.trans atomic_365_370.toFin).trans atomic_370_367.toFin).trans atomicFin_367_313).trans atomic_313_39.toFin)
theorem q_19_19 : FinImplies Eq40 Eq40 := fun _ _ _ h => h
theorem q_19_20 : FinImplies Eq40 Eq42 := (atomic_40_331.toFin.trans atomic_331_42.toFin)
theorem q_19_21 : ¬ FinImplies Eq40 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_19_22 : ¬ FinImplies Eq40 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_23 : ¬ FinImplies Eq40 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_24 : ¬ FinImplies Eq40 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_25 : ¬ FinImplies Eq40 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_26 : ¬ FinImplies Eq40 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_27 : ¬ FinImplies Eq40 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_28 : ¬ FinImplies Eq40 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_29 : ¬ FinImplies Eq40 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_30 : ¬ FinImplies Eq40 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_31 : ¬ FinImplies Eq40 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_32 : ¬ FinImplies Eq40 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_33 : ¬ FinImplies Eq40 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_34 : ¬ FinImplies Eq40 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_35 : ¬ FinImplies Eq40 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_36 : ¬ FinImplies Eq40 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_37 : ¬ FinImplies Eq40 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_38 : ¬ FinImplies Eq40 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_39 : ¬ FinImplies Eq40 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_40 : ¬ FinImplies Eq40 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_41 : ¬ FinImplies Eq40 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_42 : ¬ FinImplies Eq40 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_43 : ¬ FinImplies Eq40 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_44 : ¬ FinImplies Eq40 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_45 : ¬ FinImplies Eq40 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_19_46 : ¬ FinImplies Eq40 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_47 : ¬ FinImplies Eq40 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_48 : ¬ FinImplies Eq40 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_49 : ¬ FinImplies Eq40 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_50 : ¬ FinImplies Eq40 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_51 : ¬ FinImplies Eq40 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_52 : ¬ FinImplies Eq40 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_53 : ¬ FinImplies Eq40 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_54 : ¬ FinImplies Eq40 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_55 : ¬ FinImplies Eq40 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_56 : ¬ FinImplies Eq40 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_57 : ¬ FinImplies Eq40 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_58 : ¬ FinImplies Eq40 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_59 : ¬ FinImplies Eq40 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_60 : ¬ FinImplies Eq40 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_61 : ¬ FinImplies Eq40 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_62 : ¬ FinImplies Eq40 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_63 : ¬ FinImplies Eq40 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_64 : ¬ FinImplies Eq40 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq40 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_19_65 : FinImplies Eq40 Eq306 := ((atomic_40_331.toFin.trans atomic_331_325.toFin).trans atomic_325_306.toFin)
theorem q_19_66 : FinImplies Eq40 Eq307 := (((atomic_40_37.toFin.trans atomic_37_362.toFin).trans atomic_362_310.toFin).trans atomic_310_307.toFin)
theorem q_19_67 : FinImplies Eq40 Eq308 := ((atomic_40_37.toFin.trans atomic_37_328.toFin).trans atomic_328_308.toFin)
theorem q_19_68 : FinImplies Eq40 Eq309 := (((atomic_40_37.toFin.trans atomic_37_362.toFin).trans atomic_362_310.toFin).trans atomic_310_309.toFin)
theorem q_19_69 : FinImplies Eq40 Eq310 := ((atomic_40_37.toFin.trans atomic_37_362.toFin).trans atomic_362_310.toFin)
theorem q_19_70 : FinImplies Eq40 Eq311 := ((atomic_40_335.toFin.trans atomic_335_317.toFin).trans atomic_317_311.toFin)
theorem q_19_71 : FinImplies Eq40 Eq312 := (((atomic_40_365.toFin.trans atomic_365_370.toFin).trans atomic_370_364.toFin).trans atomic_364_312.toFin)
theorem q_19_72 : FinImplies Eq40 Eq313 := (((atomic_40_365.toFin.trans atomic_365_370.toFin).trans atomic_370_367.toFin).trans atomicFin_367_313)
theorem q_19_73 : FinImplies Eq40 Eq314 := ((atomic_40_335.toFin.trans atomic_335_317.toFin).trans atomic_317_314.toFin)
theorem q_19_74 : FinImplies Eq40 Eq317 := (atomic_40_335.toFin.trans atomic_335_317.toFin)
theorem q_19_75 : FinImplies Eq40 Eq322 := ((atomic_40_37.toFin.trans atomic_37_328.toFin).trans atomic_328_322.toFin)
theorem q_19_76 : FinImplies Eq40 Eq324 := (((atomic_40_37.toFin.trans atomic_37_378.toFin).trans atomic_378_326.toFin).trans atomic_326_324.toFin)
theorem q_19_77 : FinImplies Eq40 Eq325 := (atomic_40_331.toFin.trans atomic_331_325.toFin)
theorem q_19_78 : FinImplies Eq40 Eq326 := ((atomic_40_37.toFin.trans atomic_37_378.toFin).trans atomic_378_326.toFin)
theorem q_19_79 : FinImplies Eq40 Eq328 := (atomic_40_37.toFin.trans atomic_37_328.toFin)
theorem q_19_80 : FinImplies Eq40 Eq331 := atomic_40_331.toFin
theorem q_19_81 : FinImplies Eq40 Eq332 := (atomic_40_335.toFin.trans atomic_335_332.toFin)
theorem q_19_82 : FinImplies Eq40 Eq334 := atomic_40_334.toFin
theorem q_19_83 : FinImplies Eq40 Eq335 := atomic_40_335.toFin
theorem q_19_84 : FinImplies Eq40 Eq358 := ((atomic_40_331.toFin.trans atomic_331_325.toFin).trans atomic_325_358.toFin)
theorem q_19_85 : FinImplies Eq40 Eq359 := ((atomic_40_37.toFin.trans atomic_37_362.toFin).trans atomic_362_359.toFin)
theorem q_19_86 : FinImplies Eq40 Eq360 := ((atomic_40_37.toFin.trans atomic_37_362.toFin).trans atomic_362_360.toFin)
theorem q_19_87 : FinImplies Eq40 Eq361 := ((atomic_40_37.toFin.trans atomic_37_362.toFin).trans atomic_362_361.toFin)
theorem q_19_88 : FinImplies Eq40 Eq362 := (atomic_40_37.toFin.trans atomic_37_362.toFin)
theorem q_19_89 : FinImplies Eq40 Eq363 := ((atomic_40_365.toFin.trans atomic_365_369.toFin).trans atomic_369_363.toFin)
theorem q_19_90 : FinImplies Eq40 Eq364 := ((atomic_40_365.toFin.trans atomic_365_370.toFin).trans atomic_370_364.toFin)
theorem q_19_91 : FinImplies Eq40 Eq365 := atomic_40_365.toFin
theorem q_19_92 : FinImplies Eq40 Eq366 := ((atomic_40_365.toFin.trans atomic_365_369.toFin).trans atomic_369_366.toFin)
theorem q_19_93 : FinImplies Eq40 Eq367 := ((atomic_40_365.toFin.trans atomic_365_370.toFin).trans atomic_370_367.toFin)
theorem q_19_94 : FinImplies Eq40 Eq369 := (atomic_40_365.toFin.trans atomic_365_369.toFin)
theorem q_19_95 : FinImplies Eq40 Eq370 := (atomic_40_365.toFin.trans atomic_365_370.toFin)
theorem q_19_96 : FinImplies Eq40 Eq371 := (atomic_40_365.toFin.trans atomic_365_371.toFin)
theorem q_19_97 : FinImplies Eq40 Eq374 := (atomic_40_331.toFin.trans atomic_331_374.toFin)
theorem q_19_98 : FinImplies Eq40 Eq377 := ((atomic_40_37.toFin.trans atomic_37_378.toFin).trans atomic_378_377.toFin)
theorem q_19_99 : FinImplies Eq40 Eq378 := (atomic_40_37.toFin.trans atomic_37_378.toFin)
theorem q_19_100 : FinImplies Eq40 Eq380 := ((atomic_40_37.toFin.trans atomic_37_328.toFin).trans atomic_328_380.toFin)
theorem q_19_101 : FinImplies Eq40 Eq383 := atomic_40_383.toFin
theorem q_19_102 : FinImplies Eq40 Eq384 := ((atomic_40_335.toFin.trans atomic_335_332.toFin).trans atomic_332_384.toFin)
theorem q_19_103 : FinImplies Eq40 Eq394 := ((atomic_40_335.toFin.trans atomic_335_38.toFin).trans atomic_38_394.toFin)
theorem q_20_0 : FinImplies Eq42 Eq0 := atomic_42_0.toFin
theorem q_20_1 : ¬ FinImplies Eq42 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_2 : ¬ FinImplies Eq42 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_3 : ¬ FinImplies Eq42 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_4 : ¬ FinImplies Eq42 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_5 : ¬ FinImplies Eq42 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_6 : ¬ FinImplies Eq42 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_7 : ¬ FinImplies Eq42 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_8 : ¬ FinImplies Eq42 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_9 : ¬ FinImplies Eq42 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_10 : ¬ FinImplies Eq42 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_11 : ¬ FinImplies Eq42 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_12 : ¬ FinImplies Eq42 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_13 : ¬ FinImplies Eq42 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_14 : ¬ FinImplies Eq42 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_15 : ¬ FinImplies Eq42 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_16 : ¬ FinImplies Eq42 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_17 : ¬ FinImplies Eq42 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_18 : ¬ FinImplies Eq42 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_19 : ¬ FinImplies Eq42 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_20 : FinImplies Eq42 Eq42 := fun _ _ _ h => h
theorem q_20_21 : ¬ FinImplies Eq42 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_22 : ¬ FinImplies Eq42 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_23 : ¬ FinImplies Eq42 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_24 : ¬ FinImplies Eq42 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_25 : ¬ FinImplies Eq42 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_26 : ¬ FinImplies Eq42 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_27 : ¬ FinImplies Eq42 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_28 : ¬ FinImplies Eq42 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_29 : ¬ FinImplies Eq42 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_30 : ¬ FinImplies Eq42 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_31 : ¬ FinImplies Eq42 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_32 : ¬ FinImplies Eq42 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_33 : ¬ FinImplies Eq42 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_34 : ¬ FinImplies Eq42 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_35 : ¬ FinImplies Eq42 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_36 : ¬ FinImplies Eq42 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_37 : ¬ FinImplies Eq42 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_38 : ¬ FinImplies Eq42 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_39 : ¬ FinImplies Eq42 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_40 : ¬ FinImplies Eq42 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_41 : ¬ FinImplies Eq42 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_42 : ¬ FinImplies Eq42 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_43 : ¬ FinImplies Eq42 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_44 : ¬ FinImplies Eq42 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_45 : ¬ FinImplies Eq42 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_46 : ¬ FinImplies Eq42 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_47 : ¬ FinImplies Eq42 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_48 : ¬ FinImplies Eq42 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_49 : ¬ FinImplies Eq42 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_50 : ¬ FinImplies Eq42 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_51 : ¬ FinImplies Eq42 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_52 : ¬ FinImplies Eq42 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_53 : ¬ FinImplies Eq42 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_54 : ¬ FinImplies Eq42 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_55 : ¬ FinImplies Eq42 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_56 : ¬ FinImplies Eq42 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_57 : ¬ FinImplies Eq42 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_58 : ¬ FinImplies Eq42 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_59 : ¬ FinImplies Eq42 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_60 : ¬ FinImplies Eq42 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_61 : ¬ FinImplies Eq42 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_62 : ¬ FinImplies Eq42 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_63 : ¬ FinImplies Eq42 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_64 : ¬ FinImplies Eq42 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_65 : ¬ FinImplies Eq42 Eq306 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_66 : ¬ FinImplies Eq42 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_67 : ¬ FinImplies Eq42 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_68 : ¬ FinImplies Eq42 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_69 : ¬ FinImplies Eq42 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_70 : ¬ FinImplies Eq42 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_71 : ¬ FinImplies Eq42 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_72 : ¬ FinImplies Eq42 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_73 : ¬ FinImplies Eq42 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_74 : ¬ FinImplies Eq42 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_75 : ¬ FinImplies Eq42 Eq322 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_76 : ¬ FinImplies Eq42 Eq324 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_77 : ¬ FinImplies Eq42 Eq325 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_78 : ¬ FinImplies Eq42 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_79 : ¬ FinImplies Eq42 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_80 : ¬ FinImplies Eq42 Eq331 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_81 : ¬ FinImplies Eq42 Eq332 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_82 : ¬ FinImplies Eq42 Eq334 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_83 : ¬ FinImplies Eq42 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_84 : ¬ FinImplies Eq42 Eq358 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_85 : ¬ FinImplies Eq42 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_86 : ¬ FinImplies Eq42 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_87 : ¬ FinImplies Eq42 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_88 : ¬ FinImplies Eq42 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_89 : ¬ FinImplies Eq42 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_90 : ¬ FinImplies Eq42 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_91 : ¬ FinImplies Eq42 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_92 : ¬ FinImplies Eq42 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_93 : ¬ FinImplies Eq42 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_94 : ¬ FinImplies Eq42 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_95 : ¬ FinImplies Eq42 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_96 : ¬ FinImplies Eq42 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_20_97 : ¬ FinImplies Eq42 Eq374 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_98 : ¬ FinImplies Eq42 Eq377 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_99 : ¬ FinImplies Eq42 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_100 : ¬ FinImplies Eq42 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_20_101 : ¬ FinImplies Eq42 Eq383 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_102 : ¬ FinImplies Eq42 Eq384 := by
  intro h; have hb := @h 3 model6Magma model6_isShelf model6_sat_Eq42 ⟨2, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_20_103 : ¬ FinImplies Eq42 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq42 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)

def qRowBool_14 (cj : Fin 104) : Bool :=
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
                true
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
              true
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
                true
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
              true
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
                false

def qRowBool_15 (cj : Fin 104) : Bool :=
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

def qRowBool_16 (cj : Fin 104) : Bool :=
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

def qRowBool_17 (cj : Fin 104) : Bool :=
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

def qRowBool_18 (cj : Fin 104) : Bool :=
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
                false
              else
                true
          else
            if cj.val < 69 then
              true
            else
              if cj.val < 70 then
                false
              else
                true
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

def qRowBool_19 (cj : Fin 104) : Bool :=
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

def qRowBool_20 (cj : Fin 104) : Bool :=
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
                true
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

end

end SelfDistributive.QuotientMatrix
