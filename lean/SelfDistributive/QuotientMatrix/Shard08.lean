module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 08 (classes 56..61, 624 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_56_0 : FinImplies Eq237 Eq0 := ((((atomic_237_27.toFin.trans atomic_27_165.toFin).trans atomic_165_363.toFin).trans atomic_363_358.toFin).trans atomic_358_0.toFin)
theorem q_56_1 : ¬ FinImplies Eq237 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_2 : FinImplies Eq237 Eq2 := (atomic_237_227.toFin.trans atomic_227_2.toFin)
theorem q_56_3 : ¬ FinImplies Eq237 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_4 : ¬ FinImplies Eq237 Eq4 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_5 : FinImplies Eq237 Eq7 := ((atomic_237_227.toFin.trans atomic_227_2.toFin).trans atomic_2_7.toFin)
theorem q_56_6 : ¬ FinImplies Eq237 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_7 : ¬ FinImplies Eq237 Eq9 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_8 : ¬ FinImplies Eq237 Eq12 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_9 : ¬ FinImplies Eq237 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_10 : ¬ FinImplies Eq237 Eq15 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_11 : FinImplies Eq237 Eq22 := ((atomic_237_227.toFin.trans atomic_227_2.toFin).trans atomic_2_22.toFin)
theorem q_56_12 : ¬ FinImplies Eq237 Eq24 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_13 : ¬ FinImplies Eq237 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_14 : FinImplies Eq237 Eq27 := atomic_237_27.toFin
theorem q_56_15 : ¬ FinImplies Eq237 Eq30 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_16 : ¬ FinImplies Eq237 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_17 : ¬ FinImplies Eq237 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_18 : ¬ FinImplies Eq237 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_19 : ¬ FinImplies Eq237 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_20 : ¬ FinImplies Eq237 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_21 : FinImplies Eq237 Eq46 := ((atomic_237_227.toFin.trans atomic_227_2.toFin).trans atomic_2_46.toFin)
theorem q_56_22 : ¬ FinImplies Eq237 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_23 : ¬ FinImplies Eq237 Eq48 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_24 : ¬ FinImplies Eq237 Eq51 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_25 : ¬ FinImplies Eq237 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_26 : ¬ FinImplies Eq237 Eq54 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_27 : ¬ FinImplies Eq237 Eq61 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_28 : ¬ FinImplies Eq237 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_29 : ¬ FinImplies Eq237 Eq64 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_30 : ¬ FinImplies Eq237 Eq71 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_31 : ¬ FinImplies Eq237 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_32 : ¬ FinImplies Eq237 Eq74 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_33 : ¬ FinImplies Eq237 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_34 : ¬ FinImplies Eq237 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_35 : FinImplies Eq237 Eq103 := ((atomic_237_27.toFin.trans atomic_27_165.toFin).trans atomic_165_103.toFin)
theorem q_56_36 : ¬ FinImplies Eq237 Eq116 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_37 : ¬ FinImplies Eq237 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_38 : ¬ FinImplies Eq237 Eq123 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_39 : ¬ FinImplies Eq237 Eq137 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_56_40 : ¬ FinImplies Eq237 Eq158 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_41 : ¬ FinImplies Eq237 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_42 : ¬ FinImplies Eq237 Eq161 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_43 : FinImplies Eq237 Eq165 := (atomic_237_27.toFin.trans atomic_27_165.toFin)
theorem q_56_44 : ¬ FinImplies Eq237 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_45 : FinImplies Eq237 Eq202 := (((atomic_237_227.toFin.trans atomic_227_2.toFin).trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_56_46 : ¬ FinImplies Eq237 Eq204 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_47 : ¬ FinImplies Eq237 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_48 : FinImplies Eq237 Eq207 := ((atomic_237_27.toFin.trans atomic_27_217.toFin).trans atomic_217_207.toFin)
theorem q_56_49 : ¬ FinImplies Eq237 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_50 : ¬ FinImplies Eq237 Eq210 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_51 : FinImplies Eq237 Eq217 := (atomic_237_27.toFin.trans atomic_27_217.toFin)
theorem q_56_52 : ¬ FinImplies Eq237 Eq220 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_53 : ¬ FinImplies Eq237 Eq223 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_54 : FinImplies Eq237 Eq227 := atomic_237_227.toFin
theorem q_56_55 : ¬ FinImplies Eq237 Eq230 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_56 : FinImplies Eq237 Eq237 := fun _ _ _ h => h
theorem q_56_57 : ¬ FinImplies Eq237 Eq256 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_58 : FinImplies Eq237 Eq259 := (atomic_237_27.toFin.trans atomic_27_259.toFin)
theorem q_56_59 : ¬ FinImplies Eq237 Eq262 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_60 : ¬ FinImplies Eq237 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_61 : ¬ FinImplies Eq237 Eq265 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_62 : FinImplies Eq237 Eq269 := (atomic_237_27.toFin.trans atomic_27_269.toFin)
theorem q_56_63 : ¬ FinImplies Eq237 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_64 : ¬ FinImplies Eq237 Eq272 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_65 : FinImplies Eq237 Eq306 := (((atomic_237_27.toFin.trans atomic_27_332.toFin).trans atomic_332_325.toFin).trans atomic_325_306.toFin)
theorem q_56_66 : ¬ FinImplies Eq237 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_67 : ¬ FinImplies Eq237 Eq308 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_68 : ¬ FinImplies Eq237 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_69 : ¬ FinImplies Eq237 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_70 : ¬ FinImplies Eq237 Eq311 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_71 : ¬ FinImplies Eq237 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_72 : ¬ FinImplies Eq237 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_73 : ¬ FinImplies Eq237 Eq314 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_74 : ¬ FinImplies Eq237 Eq317 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_75 : ¬ FinImplies Eq237 Eq322 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_56_76 : ¬ FinImplies Eq237 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_77 : FinImplies Eq237 Eq325 := ((atomic_237_27.toFin.trans atomic_27_332.toFin).trans atomic_332_325.toFin)
theorem q_56_78 : ¬ FinImplies Eq237 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_79 : ¬ FinImplies Eq237 Eq328 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_80 : ¬ FinImplies Eq237 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_81 : FinImplies Eq237 Eq332 := (atomic_237_27.toFin.trans atomic_27_332.toFin)
theorem q_56_82 : ¬ FinImplies Eq237 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_83 : ¬ FinImplies Eq237 Eq335 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_56_84 : FinImplies Eq237 Eq358 := (((atomic_237_27.toFin.trans atomic_27_165.toFin).trans atomic_165_363.toFin).trans atomic_363_358.toFin)
theorem q_56_85 : ¬ FinImplies Eq237 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_86 : ¬ FinImplies Eq237 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_87 : ¬ FinImplies Eq237 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_88 : ¬ FinImplies Eq237 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_89 : FinImplies Eq237 Eq363 := ((atomic_237_27.toFin.trans atomic_27_165.toFin).trans atomic_165_363.toFin)
theorem q_56_90 : ¬ FinImplies Eq237 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_91 : ¬ FinImplies Eq237 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_92 : ¬ FinImplies Eq237 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_93 : ¬ FinImplies Eq237 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_94 : ¬ FinImplies Eq237 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_95 : ¬ FinImplies Eq237 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_56_96 : ¬ FinImplies Eq237 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_97 : FinImplies Eq237 Eq374 := ((atomic_237_27.toFin.trans atomic_27_332.toFin).trans atomic_332_374.toFin)
theorem q_56_98 : ¬ FinImplies Eq237 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_56_99 : ¬ FinImplies Eq237 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_100 : ¬ FinImplies Eq237 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq237 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_56_101 : ¬ FinImplies Eq237 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_56_102 : FinImplies Eq237 Eq384 := ((atomic_237_27.toFin.trans atomic_27_165.toFin).trans atomic_165_384.toFin)
theorem q_56_103 : ¬ FinImplies Eq237 Eq394 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq237 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_57_0 : FinImplies Eq256 Eq0 := (((atomic_256_9.toFin.trans atomic_9_360.toFin).trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_57_1 : ¬ FinImplies Eq256 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_2 : FinImplies Eq256 Eq2 := (atomic_256_259.toFin.trans atomic_259_2.toFin)
theorem q_57_3 : ¬ FinImplies Eq256 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_4 : ¬ FinImplies Eq256 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_5 : FinImplies Eq256 Eq7 := ((atomic_256_9.toFin.trans atomic_9_100.toFin).trans atomic_100_7.toFin)
theorem q_57_6 : ¬ FinImplies Eq256 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_7 : FinImplies Eq256 Eq9 := atomic_256_9.toFin
theorem q_57_8 : ¬ FinImplies Eq256 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_9 : ¬ FinImplies Eq256 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_10 : ¬ FinImplies Eq256 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_11 : FinImplies Eq256 Eq22 := ((atomic_256_24.toFin.trans atomic_24_204.toFin).trans atomic_204_22.toFin)
theorem q_57_12 : FinImplies Eq256 Eq24 := atomic_256_24.toFin
theorem q_57_13 : ¬ FinImplies Eq256 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_14 : ¬ FinImplies Eq256 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_15 : ¬ FinImplies Eq256 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_16 : ¬ FinImplies Eq256 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_17 : ¬ FinImplies Eq256 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_18 : ¬ FinImplies Eq256 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_19 : ¬ FinImplies Eq256 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_20 : ¬ FinImplies Eq256 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_21 : FinImplies Eq256 Eq46 := ((atomic_256_51.toFin.trans atomic_51_48.toFin).trans atomic_48_46.toFin)
theorem q_57_22 : ¬ FinImplies Eq256 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_23 : FinImplies Eq256 Eq48 := (atomic_256_51.toFin.trans atomic_51_48.toFin)
theorem q_57_24 : FinImplies Eq256 Eq51 := atomic_256_51.toFin
theorem q_57_25 : ¬ FinImplies Eq256 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_26 : FinImplies Eq256 Eq54 := (atomic_256_51.toFin.trans atomic_51_54.toFin)
theorem q_57_27 : ¬ FinImplies Eq256 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_28 : ¬ FinImplies Eq256 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_29 : ¬ FinImplies Eq256 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_30 : ¬ FinImplies Eq256 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_31 : ¬ FinImplies Eq256 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_32 : ¬ FinImplies Eq256 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_33 : FinImplies Eq256 Eq100 := (atomic_256_9.toFin.trans atomic_9_100.toFin)
theorem q_57_34 : ¬ FinImplies Eq256 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_35 : FinImplies Eq256 Eq103 := (atomic_256_9.toFin.trans atomic_9_103.toFin)
theorem q_57_36 : ¬ FinImplies Eq256 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_37 : ¬ FinImplies Eq256 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_38 : ¬ FinImplies Eq256 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_39 : ¬ FinImplies Eq256 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_40 : FinImplies Eq256 Eq158 := (atomic_256_9.toFin.trans atomic_9_158.toFin)
theorem q_57_41 : ¬ FinImplies Eq256 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_42 : ¬ FinImplies Eq256 Eq161 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq256 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_43 : ¬ FinImplies Eq256 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_44 : ¬ FinImplies Eq256 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_45 : FinImplies Eq256 Eq202 := ((atomic_256_24.toFin.trans atomic_24_210.toFin).trans atomic_210_202.toFin)
theorem q_57_46 : FinImplies Eq256 Eq204 := (atomic_256_24.toFin.trans atomic_24_204.toFin)
theorem q_57_47 : ¬ FinImplies Eq256 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_48 : FinImplies Eq256 Eq207 := (atomic_256_24.toFin.trans atomic_24_207.toFin)
theorem q_57_49 : ¬ FinImplies Eq256 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_50 : FinImplies Eq256 Eq210 := (atomic_256_24.toFin.trans atomic_24_210.toFin)
theorem q_57_51 : ¬ FinImplies Eq256 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_52 : ¬ FinImplies Eq256 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_53 : ¬ FinImplies Eq256 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_54 : ¬ FinImplies Eq256 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_55 : ¬ FinImplies Eq256 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_56 : ¬ FinImplies Eq256 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_57 : FinImplies Eq256 Eq256 := fun _ _ _ h => h
theorem q_57_58 : FinImplies Eq256 Eq259 := atomic_256_259.toFin
theorem q_57_59 : FinImplies Eq256 Eq262 := atomic_256_262.toFin
theorem q_57_60 : ¬ FinImplies Eq256 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_61 : ¬ FinImplies Eq256 Eq265 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq256 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_62 : ¬ FinImplies Eq256 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_63 : ¬ FinImplies Eq256 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_64 : ¬ FinImplies Eq256 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_65 : FinImplies Eq256 Eq306 := ((atomic_256_24.toFin.trans atomic_24_308.toFin).trans atomic_308_306.toFin)
theorem q_57_66 : ¬ FinImplies Eq256 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_67 : FinImplies Eq256 Eq308 := (atomic_256_24.toFin.trans atomic_24_308.toFin)
theorem q_57_68 : ¬ FinImplies Eq256 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_69 : ¬ FinImplies Eq256 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_70 : ¬ FinImplies Eq256 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_71 : ¬ FinImplies Eq256 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_72 : ¬ FinImplies Eq256 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_73 : ¬ FinImplies Eq256 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_74 : ¬ FinImplies Eq256 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_75 : FinImplies Eq256 Eq322 := (atomic_256_24.toFin.trans atomic_24_322.toFin)
theorem q_57_76 : ¬ FinImplies Eq256 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_77 : FinImplies Eq256 Eq325 := ((atomic_256_259.toFin.trans atomic_259_2.toFin).trans atomic_2_325.toFin)
theorem q_57_78 : ¬ FinImplies Eq256 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_79 : ¬ FinImplies Eq256 Eq328 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq256 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_80 : ¬ FinImplies Eq256 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_81 : ¬ FinImplies Eq256 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_82 : ¬ FinImplies Eq256 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_83 : ¬ FinImplies Eq256 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_84 : FinImplies Eq256 Eq358 := ((atomic_256_9.toFin.trans atomic_9_360.toFin).trans atomic_360_358.toFin)
theorem q_57_85 : ¬ FinImplies Eq256 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_86 : FinImplies Eq256 Eq360 := (atomic_256_9.toFin.trans atomic_9_360.toFin)
theorem q_57_87 : ¬ FinImplies Eq256 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_88 : ¬ FinImplies Eq256 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_89 : ¬ FinImplies Eq256 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_90 : ¬ FinImplies Eq256 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_91 : ¬ FinImplies Eq256 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_92 : ¬ FinImplies Eq256 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_93 : ¬ FinImplies Eq256 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_94 : ¬ FinImplies Eq256 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_95 : ¬ FinImplies Eq256 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_96 : ¬ FinImplies Eq256 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_57_97 : FinImplies Eq256 Eq374 := ((atomic_256_9.toFin.trans atomic_9_158.toFin).trans atomic_158_374.toFin)
theorem q_57_98 : FinImplies Eq256 Eq377 := (atomic_256_9.toFin.trans atomic_9_377.toFin)
theorem q_57_99 : ¬ FinImplies Eq256 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq256 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_100 : ¬ FinImplies Eq256 Eq380 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_57_101 : ¬ FinImplies Eq256 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_102 : ¬ FinImplies Eq256 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_57_103 : ¬ FinImplies Eq256 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq256 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_0 : FinImplies Eq259 Eq0 := (((atomic_259_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_58_1 : ¬ FinImplies Eq259 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_2 : FinImplies Eq259 Eq2 := atomic_259_2.toFin
theorem q_58_3 : ¬ FinImplies Eq259 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_4 : ¬ FinImplies Eq259 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_5 : FinImplies Eq259 Eq7 := (atomic_259_2.toFin.trans atomic_2_7.toFin)
theorem q_58_6 : ¬ FinImplies Eq259 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_7 : ¬ FinImplies Eq259 Eq9 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_8 : ¬ FinImplies Eq259 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_9 : ¬ FinImplies Eq259 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_10 : ¬ FinImplies Eq259 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_11 : FinImplies Eq259 Eq22 := (atomic_259_2.toFin.trans atomic_2_22.toFin)
theorem q_58_12 : ¬ FinImplies Eq259 Eq24 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_13 : ¬ FinImplies Eq259 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_14 : ¬ FinImplies Eq259 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_15 : ¬ FinImplies Eq259 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_16 : ¬ FinImplies Eq259 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_17 : ¬ FinImplies Eq259 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_18 : ¬ FinImplies Eq259 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_19 : ¬ FinImplies Eq259 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_20 : ¬ FinImplies Eq259 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_21 : FinImplies Eq259 Eq46 := (atomic_259_2.toFin.trans atomic_2_46.toFin)
theorem q_58_22 : ¬ FinImplies Eq259 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_23 : ¬ FinImplies Eq259 Eq48 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_24 : ¬ FinImplies Eq259 Eq51 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_25 : ¬ FinImplies Eq259 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_26 : ¬ FinImplies Eq259 Eq54 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_27 : ¬ FinImplies Eq259 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_28 : ¬ FinImplies Eq259 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_29 : ¬ FinImplies Eq259 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_30 : ¬ FinImplies Eq259 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_31 : ¬ FinImplies Eq259 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_32 : ¬ FinImplies Eq259 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_33 : ¬ FinImplies Eq259 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_34 : ¬ FinImplies Eq259 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_35 : FinImplies Eq259 Eq103 := atomic_259_103.toFin
theorem q_58_36 : ¬ FinImplies Eq259 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_37 : ¬ FinImplies Eq259 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_38 : ¬ FinImplies Eq259 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_39 : ¬ FinImplies Eq259 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_40 : ¬ FinImplies Eq259 Eq158 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_41 : ¬ FinImplies Eq259 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_42 : ¬ FinImplies Eq259 Eq161 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_43 : ¬ FinImplies Eq259 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_44 : ¬ FinImplies Eq259 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_45 : FinImplies Eq259 Eq202 := ((atomic_259_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_58_46 : ¬ FinImplies Eq259 Eq204 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_47 : ¬ FinImplies Eq259 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_48 : FinImplies Eq259 Eq207 := atomic_259_207.toFin
theorem q_58_49 : ¬ FinImplies Eq259 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_50 : ¬ FinImplies Eq259 Eq210 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_51 : ¬ FinImplies Eq259 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_52 : ¬ FinImplies Eq259 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_53 : ¬ FinImplies Eq259 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_54 : ¬ FinImplies Eq259 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_55 : ¬ FinImplies Eq259 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_56 : ¬ FinImplies Eq259 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_57 : ¬ FinImplies Eq259 Eq256 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_58 : FinImplies Eq259 Eq259 := fun _ _ _ h => h
theorem q_58_59 : ¬ FinImplies Eq259 Eq262 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_60 : ¬ FinImplies Eq259 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_61 : ¬ FinImplies Eq259 Eq265 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_62 : ¬ FinImplies Eq259 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_63 : ¬ FinImplies Eq259 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_64 : ¬ FinImplies Eq259 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_65 : FinImplies Eq259 Eq306 := ((atomic_259_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_58_66 : ¬ FinImplies Eq259 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_67 : ¬ FinImplies Eq259 Eq308 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_68 : ¬ FinImplies Eq259 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_69 : ¬ FinImplies Eq259 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_70 : ¬ FinImplies Eq259 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_71 : ¬ FinImplies Eq259 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_72 : ¬ FinImplies Eq259 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_73 : ¬ FinImplies Eq259 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_74 : ¬ FinImplies Eq259 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_75 : ¬ FinImplies Eq259 Eq322 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_76 : ¬ FinImplies Eq259 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_77 : FinImplies Eq259 Eq325 := (atomic_259_2.toFin.trans atomic_2_325.toFin)
theorem q_58_78 : ¬ FinImplies Eq259 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_79 : ¬ FinImplies Eq259 Eq328 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq259 ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_80 : ¬ FinImplies Eq259 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_81 : ¬ FinImplies Eq259 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_82 : ¬ FinImplies Eq259 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_83 : ¬ FinImplies Eq259 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_84 : FinImplies Eq259 Eq358 := ((atomic_259_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_58_85 : ¬ FinImplies Eq259 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_86 : ¬ FinImplies Eq259 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_87 : ¬ FinImplies Eq259 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_88 : ¬ FinImplies Eq259 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_89 : ¬ FinImplies Eq259 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_90 : ¬ FinImplies Eq259 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_91 : ¬ FinImplies Eq259 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_92 : ¬ FinImplies Eq259 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_93 : ¬ FinImplies Eq259 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_94 : ¬ FinImplies Eq259 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_95 : ¬ FinImplies Eq259 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_96 : ¬ FinImplies Eq259 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_97 : FinImplies Eq259 Eq374 := (atomic_259_2.toFin.trans atomic_2_374.toFin)
theorem q_58_98 : ¬ FinImplies Eq259 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq259 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_58_99 : ¬ FinImplies Eq259 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq259 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_100 : ¬ FinImplies Eq259 Eq380 := by
  intro h; have hb := @h 3 model13Magma model13_isShelf model13_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_58_101 : ¬ FinImplies Eq259 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_102 : ¬ FinImplies Eq259 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_58_103 : ¬ FinImplies Eq259 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq259 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_0 : FinImplies Eq262 Eq0 := (((atomic_262_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_59_1 : ¬ FinImplies Eq262 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_2 : FinImplies Eq262 Eq2 := atomic_262_2.toFin
theorem q_59_3 : ¬ FinImplies Eq262 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_4 : ¬ FinImplies Eq262 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_5 : FinImplies Eq262 Eq7 := (atomic_262_2.toFin.trans atomic_2_7.toFin)
theorem q_59_6 : ¬ FinImplies Eq262 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_7 : ¬ FinImplies Eq262 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_8 : ¬ FinImplies Eq262 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_9 : ¬ FinImplies Eq262 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_10 : ¬ FinImplies Eq262 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_11 : FinImplies Eq262 Eq22 := (atomic_262_2.toFin.trans atomic_2_22.toFin)
theorem q_59_12 : ¬ FinImplies Eq262 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_13 : ¬ FinImplies Eq262 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_14 : ¬ FinImplies Eq262 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_15 : ¬ FinImplies Eq262 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_16 : ¬ FinImplies Eq262 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_17 : ¬ FinImplies Eq262 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_18 : ¬ FinImplies Eq262 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_19 : ¬ FinImplies Eq262 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_20 : ¬ FinImplies Eq262 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_21 : FinImplies Eq262 Eq46 := (atomic_262_2.toFin.trans atomic_2_46.toFin)
theorem q_59_22 : ¬ FinImplies Eq262 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_23 : ¬ FinImplies Eq262 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_24 : ¬ FinImplies Eq262 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_25 : ¬ FinImplies Eq262 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_26 : ¬ FinImplies Eq262 Eq54 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq262 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_27 : ¬ FinImplies Eq262 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_28 : ¬ FinImplies Eq262 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_29 : ¬ FinImplies Eq262 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_30 : ¬ FinImplies Eq262 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_31 : ¬ FinImplies Eq262 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_32 : ¬ FinImplies Eq262 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_33 : ¬ FinImplies Eq262 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_34 : ¬ FinImplies Eq262 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_35 : ¬ FinImplies Eq262 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_36 : ¬ FinImplies Eq262 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_37 : ¬ FinImplies Eq262 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_38 : ¬ FinImplies Eq262 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_39 : ¬ FinImplies Eq262 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_40 : ¬ FinImplies Eq262 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_41 : ¬ FinImplies Eq262 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_42 : ¬ FinImplies Eq262 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_43 : ¬ FinImplies Eq262 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_44 : ¬ FinImplies Eq262 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_45 : FinImplies Eq262 Eq202 := ((atomic_262_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_59_46 : ¬ FinImplies Eq262 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_47 : ¬ FinImplies Eq262 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_48 : ¬ FinImplies Eq262 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_49 : ¬ FinImplies Eq262 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_50 : ¬ FinImplies Eq262 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_51 : ¬ FinImplies Eq262 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_52 : ¬ FinImplies Eq262 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_53 : ¬ FinImplies Eq262 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_54 : ¬ FinImplies Eq262 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_55 : ¬ FinImplies Eq262 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_56 : ¬ FinImplies Eq262 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_57 : ¬ FinImplies Eq262 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_58 : ¬ FinImplies Eq262 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_59 : FinImplies Eq262 Eq262 := fun _ _ _ h => h
theorem q_59_60 : ¬ FinImplies Eq262 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_61 : ¬ FinImplies Eq262 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_62 : ¬ FinImplies Eq262 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_63 : ¬ FinImplies Eq262 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_64 : ¬ FinImplies Eq262 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_65 : FinImplies Eq262 Eq306 := ((atomic_262_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_59_66 : ¬ FinImplies Eq262 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_67 : ¬ FinImplies Eq262 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_68 : ¬ FinImplies Eq262 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_69 : ¬ FinImplies Eq262 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_70 : ¬ FinImplies Eq262 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_71 : ¬ FinImplies Eq262 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_72 : ¬ FinImplies Eq262 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_73 : ¬ FinImplies Eq262 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_74 : ¬ FinImplies Eq262 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_75 : ¬ FinImplies Eq262 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_76 : ¬ FinImplies Eq262 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_77 : FinImplies Eq262 Eq325 := (atomic_262_2.toFin.trans atomic_2_325.toFin)
theorem q_59_78 : ¬ FinImplies Eq262 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_79 : ¬ FinImplies Eq262 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_80 : ¬ FinImplies Eq262 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_81 : ¬ FinImplies Eq262 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_82 : ¬ FinImplies Eq262 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_83 : ¬ FinImplies Eq262 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_84 : FinImplies Eq262 Eq358 := ((atomic_262_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_59_85 : ¬ FinImplies Eq262 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_86 : ¬ FinImplies Eq262 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_87 : ¬ FinImplies Eq262 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_88 : ¬ FinImplies Eq262 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_89 : ¬ FinImplies Eq262 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_90 : ¬ FinImplies Eq262 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_91 : ¬ FinImplies Eq262 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_92 : ¬ FinImplies Eq262 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_93 : ¬ FinImplies Eq262 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_94 : ¬ FinImplies Eq262 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_95 : ¬ FinImplies Eq262 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_96 : ¬ FinImplies Eq262 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_59_97 : FinImplies Eq262 Eq374 := (atomic_262_2.toFin.trans atomic_2_374.toFin)
theorem q_59_98 : ¬ FinImplies Eq262 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_99 : ¬ FinImplies Eq262 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_100 : ¬ FinImplies Eq262 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_101 : ¬ FinImplies Eq262 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_102 : ¬ FinImplies Eq262 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_59_103 : ¬ FinImplies Eq262 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq262 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_0 : FinImplies Eq263 Eq0 := (((atomic_263_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_60_1 : ¬ FinImplies Eq263 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_2 : FinImplies Eq263 Eq2 := atomic_263_2.toFin
theorem q_60_3 : ¬ FinImplies Eq263 Eq3 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_4 : ¬ FinImplies Eq263 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_5 : FinImplies Eq263 Eq7 := (atomic_263_2.toFin.trans atomic_2_7.toFin)
theorem q_60_6 : ¬ FinImplies Eq263 Eq8 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_7 : ¬ FinImplies Eq263 Eq9 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_8 : ¬ FinImplies Eq263 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_9 : ¬ FinImplies Eq263 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_10 : ¬ FinImplies Eq263 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_11 : FinImplies Eq263 Eq22 := (atomic_263_2.toFin.trans atomic_2_22.toFin)
theorem q_60_12 : ¬ FinImplies Eq263 Eq24 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_13 : ¬ FinImplies Eq263 Eq25 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_14 : ¬ FinImplies Eq263 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_15 : ¬ FinImplies Eq263 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_16 : ¬ FinImplies Eq263 Eq37 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_17 : ¬ FinImplies Eq263 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_18 : ¬ FinImplies Eq263 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_19 : ¬ FinImplies Eq263 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_20 : ¬ FinImplies Eq263 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_21 : FinImplies Eq263 Eq46 := (atomic_263_2.toFin.trans atomic_2_46.toFin)
theorem q_60_22 : ¬ FinImplies Eq263 Eq47 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_23 : ¬ FinImplies Eq263 Eq48 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_24 : ¬ FinImplies Eq263 Eq51 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_25 : ¬ FinImplies Eq263 Eq52 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_26 : ¬ FinImplies Eq263 Eq54 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_27 : ¬ FinImplies Eq263 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_28 : ¬ FinImplies Eq263 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_29 : ¬ FinImplies Eq263 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_30 : ¬ FinImplies Eq263 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_31 : ¬ FinImplies Eq263 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_32 : ¬ FinImplies Eq263 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_33 : ¬ FinImplies Eq263 Eq100 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_34 : ¬ FinImplies Eq263 Eq101 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_35 : ¬ FinImplies Eq263 Eq103 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_36 : ¬ FinImplies Eq263 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_37 : ¬ FinImplies Eq263 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_38 : ¬ FinImplies Eq263 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_39 : ¬ FinImplies Eq263 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_40 : ¬ FinImplies Eq263 Eq158 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_41 : ¬ FinImplies Eq263 Eq160 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_42 : ¬ FinImplies Eq263 Eq161 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_43 : ¬ FinImplies Eq263 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_44 : ¬ FinImplies Eq263 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_45 : FinImplies Eq263 Eq202 := ((atomic_263_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_60_46 : ¬ FinImplies Eq263 Eq204 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_47 : ¬ FinImplies Eq263 Eq205 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_48 : ¬ FinImplies Eq263 Eq207 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_49 : ¬ FinImplies Eq263 Eq208 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_50 : ¬ FinImplies Eq263 Eq210 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_51 : ¬ FinImplies Eq263 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_52 : ¬ FinImplies Eq263 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_53 : ¬ FinImplies Eq263 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_54 : ¬ FinImplies Eq263 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_55 : ¬ FinImplies Eq263 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_56 : ¬ FinImplies Eq263 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_57 : ¬ FinImplies Eq263 Eq256 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_58 : ¬ FinImplies Eq263 Eq259 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_59 : ¬ FinImplies Eq263 Eq262 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_60 : FinImplies Eq263 Eq263 := fun _ _ _ h => h
theorem q_60_61 : ¬ FinImplies Eq263 Eq265 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_62 : ¬ FinImplies Eq263 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_63 : ¬ FinImplies Eq263 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_64 : ¬ FinImplies Eq263 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_65 : FinImplies Eq263 Eq306 := ((atomic_263_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_60_66 : ¬ FinImplies Eq263 Eq307 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_67 : ¬ FinImplies Eq263 Eq308 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_68 : ¬ FinImplies Eq263 Eq309 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_69 : ¬ FinImplies Eq263 Eq310 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_70 : ¬ FinImplies Eq263 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_71 : ¬ FinImplies Eq263 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_72 : ¬ FinImplies Eq263 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_73 : ¬ FinImplies Eq263 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_74 : ¬ FinImplies Eq263 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_75 : ¬ FinImplies Eq263 Eq322 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_76 : ¬ FinImplies Eq263 Eq324 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_77 : FinImplies Eq263 Eq325 := (atomic_263_2.toFin.trans atomic_2_325.toFin)
theorem q_60_78 : ¬ FinImplies Eq263 Eq326 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_79 : ¬ FinImplies Eq263 Eq328 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_80 : ¬ FinImplies Eq263 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_81 : ¬ FinImplies Eq263 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_82 : ¬ FinImplies Eq263 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_83 : ¬ FinImplies Eq263 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_84 : FinImplies Eq263 Eq358 := ((atomic_263_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_60_85 : ¬ FinImplies Eq263 Eq359 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_86 : ¬ FinImplies Eq263 Eq360 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_87 : ¬ FinImplies Eq263 Eq361 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_88 : ¬ FinImplies Eq263 Eq362 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_89 : ¬ FinImplies Eq263 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_90 : ¬ FinImplies Eq263 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_91 : ¬ FinImplies Eq263 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_92 : ¬ FinImplies Eq263 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_93 : ¬ FinImplies Eq263 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_94 : ¬ FinImplies Eq263 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_95 : ¬ FinImplies Eq263 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_96 : ¬ FinImplies Eq263 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_60_97 : FinImplies Eq263 Eq374 := (atomic_263_2.toFin.trans atomic_2_374.toFin)
theorem q_60_98 : ¬ FinImplies Eq263 Eq377 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_99 : ¬ FinImplies Eq263 Eq378 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_100 : ¬ FinImplies Eq263 Eq380 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_101 : ¬ FinImplies Eq263 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_102 : ¬ FinImplies Eq263 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_60_103 : ¬ FinImplies Eq263 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq263 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_0 : FinImplies Eq265 Eq0 := (((atomic_265_328.toFin.trans atomic_328_308.toFin).trans atomic_308_306.toFin).trans atomic_306_0.toFin)
theorem q_61_1 : ¬ FinImplies Eq265 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_2 : FinImplies Eq265 Eq2 := ((atomic_265_256.toFin.trans atomic_256_259.toFin).trans atomic_259_2.toFin)
theorem q_61_3 : ¬ FinImplies Eq265 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_4 : ¬ FinImplies Eq265 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_5 : FinImplies Eq265 Eq7 := (((atomic_265_161.toFin.trans atomic_161_9.toFin).trans atomic_9_100.toFin).trans atomic_100_7.toFin)
theorem q_61_6 : ¬ FinImplies Eq265 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_7 : FinImplies Eq265 Eq9 := (atomic_265_161.toFin.trans atomic_161_9.toFin)
theorem q_61_8 : ¬ FinImplies Eq265 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_9 : ¬ FinImplies Eq265 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_10 : ¬ FinImplies Eq265 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_11 : FinImplies Eq265 Eq22 := (((atomic_265_256.toFin.trans atomic_256_24.toFin).trans atomic_24_204.toFin).trans atomic_204_22.toFin)
theorem q_61_12 : FinImplies Eq265 Eq24 := (atomic_265_256.toFin.trans atomic_256_24.toFin)
theorem q_61_13 : ¬ FinImplies Eq265 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_14 : ¬ FinImplies Eq265 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_15 : ¬ FinImplies Eq265 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_16 : ¬ FinImplies Eq265 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_17 : ¬ FinImplies Eq265 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_18 : ¬ FinImplies Eq265 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_19 : ¬ FinImplies Eq265 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_20 : ¬ FinImplies Eq265 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_21 : FinImplies Eq265 Eq46 := (((atomic_265_256.toFin.trans atomic_256_51.toFin).trans atomic_51_48.toFin).trans atomic_48_46.toFin)
theorem q_61_22 : ¬ FinImplies Eq265 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_23 : FinImplies Eq265 Eq48 := ((atomic_265_256.toFin.trans atomic_256_51.toFin).trans atomic_51_48.toFin)
theorem q_61_24 : FinImplies Eq265 Eq51 := (atomic_265_256.toFin.trans atomic_256_51.toFin)
theorem q_61_25 : ¬ FinImplies Eq265 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_26 : FinImplies Eq265 Eq54 := ((atomic_265_256.toFin.trans atomic_256_51.toFin).trans atomic_51_54.toFin)
theorem q_61_27 : ¬ FinImplies Eq265 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_28 : ¬ FinImplies Eq265 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_29 : ¬ FinImplies Eq265 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_30 : ¬ FinImplies Eq265 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_31 : ¬ FinImplies Eq265 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_32 : ¬ FinImplies Eq265 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_33 : FinImplies Eq265 Eq100 := ((atomic_265_161.toFin.trans atomic_161_9.toFin).trans atomic_9_100.toFin)
theorem q_61_34 : ¬ FinImplies Eq265 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_35 : FinImplies Eq265 Eq103 := ((atomic_265_161.toFin.trans atomic_161_9.toFin).trans atomic_9_103.toFin)
theorem q_61_36 : ¬ FinImplies Eq265 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_37 : ¬ FinImplies Eq265 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_38 : ¬ FinImplies Eq265 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_39 : ¬ FinImplies Eq265 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_40 : FinImplies Eq265 Eq158 := ((atomic_265_161.toFin.trans atomic_161_9.toFin).trans atomic_9_158.toFin)
theorem q_61_41 : ¬ FinImplies Eq265 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_42 : FinImplies Eq265 Eq161 := atomic_265_161.toFin
theorem q_61_43 : ¬ FinImplies Eq265 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_44 : ¬ FinImplies Eq265 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_45 : FinImplies Eq265 Eq202 := (((atomic_265_256.toFin.trans atomic_256_24.toFin).trans atomic_24_210.toFin).trans atomic_210_202.toFin)
theorem q_61_46 : FinImplies Eq265 Eq204 := ((atomic_265_256.toFin.trans atomic_256_24.toFin).trans atomic_24_204.toFin)
theorem q_61_47 : ¬ FinImplies Eq265 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_48 : FinImplies Eq265 Eq207 := ((atomic_265_256.toFin.trans atomic_256_24.toFin).trans atomic_24_207.toFin)
theorem q_61_49 : ¬ FinImplies Eq265 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_50 : FinImplies Eq265 Eq210 := ((atomic_265_256.toFin.trans atomic_256_24.toFin).trans atomic_24_210.toFin)
theorem q_61_51 : ¬ FinImplies Eq265 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_52 : ¬ FinImplies Eq265 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_53 : ¬ FinImplies Eq265 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_54 : ¬ FinImplies Eq265 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_55 : ¬ FinImplies Eq265 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_56 : ¬ FinImplies Eq265 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_57 : FinImplies Eq265 Eq256 := atomic_265_256.toFin
theorem q_61_58 : FinImplies Eq265 Eq259 := (atomic_265_256.toFin.trans atomic_256_259.toFin)
theorem q_61_59 : FinImplies Eq265 Eq262 := (atomic_265_256.toFin.trans atomic_256_262.toFin)
theorem q_61_60 : ¬ FinImplies Eq265 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_61 : FinImplies Eq265 Eq265 := fun _ _ _ h => h
theorem q_61_62 : ¬ FinImplies Eq265 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_63 : ¬ FinImplies Eq265 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_64 : ¬ FinImplies Eq265 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_65 : FinImplies Eq265 Eq306 := ((atomic_265_328.toFin.trans atomic_328_308.toFin).trans atomic_308_306.toFin)
theorem q_61_66 : ¬ FinImplies Eq265 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_67 : FinImplies Eq265 Eq308 := (atomic_265_328.toFin.trans atomic_328_308.toFin)
theorem q_61_68 : ¬ FinImplies Eq265 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_69 : ¬ FinImplies Eq265 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_70 : ¬ FinImplies Eq265 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_71 : ¬ FinImplies Eq265 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_72 : ¬ FinImplies Eq265 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_73 : ¬ FinImplies Eq265 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_74 : ¬ FinImplies Eq265 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_75 : FinImplies Eq265 Eq322 := (atomic_265_328.toFin.trans atomic_328_322.toFin)
theorem q_61_76 : ¬ FinImplies Eq265 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_77 : FinImplies Eq265 Eq325 := (atomic_265_328.toFin.trans atomic_328_325.toFin)
theorem q_61_78 : ¬ FinImplies Eq265 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_79 : FinImplies Eq265 Eq328 := atomic_265_328.toFin
theorem q_61_80 : ¬ FinImplies Eq265 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_81 : ¬ FinImplies Eq265 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_82 : ¬ FinImplies Eq265 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_83 : ¬ FinImplies Eq265 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_84 : FinImplies Eq265 Eq358 := ((atomic_265_328.toFin.trans atomic_328_325.toFin).trans atomic_325_358.toFin)
theorem q_61_85 : ¬ FinImplies Eq265 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_86 : FinImplies Eq265 Eq360 := ((atomic_265_161.toFin.trans atomic_161_9.toFin).trans atomic_9_360.toFin)
theorem q_61_87 : ¬ FinImplies Eq265 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_88 : ¬ FinImplies Eq265 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_89 : ¬ FinImplies Eq265 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_90 : ¬ FinImplies Eq265 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_91 : ¬ FinImplies Eq265 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_92 : ¬ FinImplies Eq265 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_93 : ¬ FinImplies Eq265 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_94 : ¬ FinImplies Eq265 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_95 : ¬ FinImplies Eq265 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_96 : ¬ FinImplies Eq265 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_61_97 : FinImplies Eq265 Eq374 := ((atomic_265_161.toFin.trans atomic_161_380.toFin).trans atomic_380_374.toFin)
theorem q_61_98 : FinImplies Eq265 Eq377 := ((atomic_265_161.toFin.trans atomic_161_9.toFin).trans atomic_9_377.toFin)
theorem q_61_99 : ¬ FinImplies Eq265 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq265 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_100 : FinImplies Eq265 Eq380 := (atomic_265_161.toFin.trans atomic_161_380.toFin)
theorem q_61_101 : ¬ FinImplies Eq265 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_102 : ¬ FinImplies Eq265 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_61_103 : ¬ FinImplies Eq265 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq265 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_56 (cj : Fin 104) : Bool :=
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
                true
          else
            if cj.val < 56 then
              false
            else
              if cj.val < 57 then
                true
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

def qRowBool_57 (cj : Fin 104) : Bool :=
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

def qRowBool_58 (cj : Fin 104) : Bool :=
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

def qRowBool_59 (cj : Fin 104) : Bool :=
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

def qRowBool_60 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_61 (cj : Fin 104) : Bool :=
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

end

end SelfDistributive.QuotientMatrix
