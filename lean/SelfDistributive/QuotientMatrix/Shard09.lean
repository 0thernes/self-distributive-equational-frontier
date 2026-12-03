module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 09 (classes 62..67, 624 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_62_0 : FinImplies Eq269 Eq0 := (((atomic_269_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_62_1 : ¬ FinImplies Eq269 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_2 : FinImplies Eq269 Eq2 := atomic_269_2.toFin
theorem q_62_3 : ¬ FinImplies Eq269 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_4 : ¬ FinImplies Eq269 Eq4 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_5 : FinImplies Eq269 Eq7 := (atomic_269_2.toFin.trans atomic_2_7.toFin)
theorem q_62_6 : ¬ FinImplies Eq269 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_7 : ¬ FinImplies Eq269 Eq9 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_8 : ¬ FinImplies Eq269 Eq12 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_9 : ¬ FinImplies Eq269 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_10 : ¬ FinImplies Eq269 Eq15 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_11 : FinImplies Eq269 Eq22 := (atomic_269_2.toFin.trans atomic_2_22.toFin)
theorem q_62_12 : ¬ FinImplies Eq269 Eq24 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_13 : ¬ FinImplies Eq269 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_14 : ¬ FinImplies Eq269 Eq27 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_15 : ¬ FinImplies Eq269 Eq30 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_16 : ¬ FinImplies Eq269 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_17 : ¬ FinImplies Eq269 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_18 : ¬ FinImplies Eq269 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_19 : ¬ FinImplies Eq269 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_20 : ¬ FinImplies Eq269 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_21 : FinImplies Eq269 Eq46 := (atomic_269_2.toFin.trans atomic_2_46.toFin)
theorem q_62_22 : ¬ FinImplies Eq269 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_23 : ¬ FinImplies Eq269 Eq48 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_24 : ¬ FinImplies Eq269 Eq51 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_25 : ¬ FinImplies Eq269 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_26 : ¬ FinImplies Eq269 Eq54 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_27 : ¬ FinImplies Eq269 Eq61 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_28 : ¬ FinImplies Eq269 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_29 : ¬ FinImplies Eq269 Eq64 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_30 : ¬ FinImplies Eq269 Eq71 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_31 : ¬ FinImplies Eq269 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_32 : ¬ FinImplies Eq269 Eq74 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_33 : ¬ FinImplies Eq269 Eq100 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_34 : ¬ FinImplies Eq269 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_35 : ¬ FinImplies Eq269 Eq103 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_36 : ¬ FinImplies Eq269 Eq116 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_37 : ¬ FinImplies Eq269 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_38 : ¬ FinImplies Eq269 Eq123 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_39 : ¬ FinImplies Eq269 Eq137 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_62_40 : ¬ FinImplies Eq269 Eq158 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_41 : ¬ FinImplies Eq269 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_42 : ¬ FinImplies Eq269 Eq161 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_43 : ¬ FinImplies Eq269 Eq165 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_44 : ¬ FinImplies Eq269 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_45 : FinImplies Eq269 Eq202 := ((atomic_269_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_62_46 : ¬ FinImplies Eq269 Eq204 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_47 : ¬ FinImplies Eq269 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_48 : ¬ FinImplies Eq269 Eq207 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_49 : ¬ FinImplies Eq269 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_50 : ¬ FinImplies Eq269 Eq210 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_51 : ¬ FinImplies Eq269 Eq217 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_52 : ¬ FinImplies Eq269 Eq220 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_53 : ¬ FinImplies Eq269 Eq223 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_54 : ¬ FinImplies Eq269 Eq227 := by
  intro h; have hb := @h 5 model27Magma model27_isShelf model27_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_55 : ¬ FinImplies Eq269 Eq230 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_56 : ¬ FinImplies Eq269 Eq237 := by
  intro h; have hb := @h 5 model27Magma model27_isShelf model27_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_57 : ¬ FinImplies Eq269 Eq256 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_58 : ¬ FinImplies Eq269 Eq259 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_59 : ¬ FinImplies Eq269 Eq262 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_60 : ¬ FinImplies Eq269 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_61 : ¬ FinImplies Eq269 Eq265 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_62 : FinImplies Eq269 Eq269 := fun _ _ _ h => h
theorem q_62_63 : ¬ FinImplies Eq269 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_64 : ¬ FinImplies Eq269 Eq272 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_65 : FinImplies Eq269 Eq306 := ((atomic_269_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_62_66 : ¬ FinImplies Eq269 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_67 : ¬ FinImplies Eq269 Eq308 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_68 : ¬ FinImplies Eq269 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_69 : ¬ FinImplies Eq269 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_70 : ¬ FinImplies Eq269 Eq311 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_71 : ¬ FinImplies Eq269 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_72 : ¬ FinImplies Eq269 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_73 : ¬ FinImplies Eq269 Eq314 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_74 : ¬ FinImplies Eq269 Eq317 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_75 : ¬ FinImplies Eq269 Eq322 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_62_76 : ¬ FinImplies Eq269 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_77 : FinImplies Eq269 Eq325 := (atomic_269_2.toFin.trans atomic_2_325.toFin)
theorem q_62_78 : ¬ FinImplies Eq269 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_79 : ¬ FinImplies Eq269 Eq328 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_80 : ¬ FinImplies Eq269 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_81 : ¬ FinImplies Eq269 Eq332 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_82 : ¬ FinImplies Eq269 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_83 : ¬ FinImplies Eq269 Eq335 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_62_84 : FinImplies Eq269 Eq358 := ((atomic_269_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_62_85 : ¬ FinImplies Eq269 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_86 : ¬ FinImplies Eq269 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_87 : ¬ FinImplies Eq269 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_88 : ¬ FinImplies Eq269 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_89 : ¬ FinImplies Eq269 Eq363 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_90 : ¬ FinImplies Eq269 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_91 : ¬ FinImplies Eq269 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_92 : ¬ FinImplies Eq269 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_93 : ¬ FinImplies Eq269 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_94 : ¬ FinImplies Eq269 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_95 : ¬ FinImplies Eq269 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_62_96 : ¬ FinImplies Eq269 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_97 : FinImplies Eq269 Eq374 := (atomic_269_2.toFin.trans atomic_2_374.toFin)
theorem q_62_98 : ¬ FinImplies Eq269 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_62_99 : ¬ FinImplies Eq269 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_100 : ¬ FinImplies Eq269 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq269 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_62_101 : ¬ FinImplies Eq269 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_102 : ¬ FinImplies Eq269 Eq384 := by
  intro h; have hb := @h 8 model34Magma model34_isShelf model34_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_62_103 : ¬ FinImplies Eq269 Eq394 := by
  intro h; have hb := @h 4 model17Magma model17_isShelf model17_sat_Eq269 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_63_0 : FinImplies Eq270 Eq0 := (((atomic_270_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_63_1 : ¬ FinImplies Eq270 Eq1 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_2 : FinImplies Eq270 Eq2 := atomic_270_2.toFin
theorem q_63_3 : ¬ FinImplies Eq270 Eq3 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_4 : ¬ FinImplies Eq270 Eq4 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_5 : FinImplies Eq270 Eq7 := (atomic_270_2.toFin.trans atomic_2_7.toFin)
theorem q_63_6 : ¬ FinImplies Eq270 Eq8 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_7 : ¬ FinImplies Eq270 Eq9 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_8 : ¬ FinImplies Eq270 Eq12 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_9 : ¬ FinImplies Eq270 Eq13 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_10 : ¬ FinImplies Eq270 Eq15 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_11 : FinImplies Eq270 Eq22 := (atomic_270_2.toFin.trans atomic_2_22.toFin)
theorem q_63_12 : ¬ FinImplies Eq270 Eq24 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_13 : ¬ FinImplies Eq270 Eq25 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_14 : ¬ FinImplies Eq270 Eq27 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_15 : ¬ FinImplies Eq270 Eq30 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_16 : ¬ FinImplies Eq270 Eq37 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_17 : ¬ FinImplies Eq270 Eq38 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_18 : ¬ FinImplies Eq270 Eq39 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_19 : ¬ FinImplies Eq270 Eq40 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_20 : ¬ FinImplies Eq270 Eq42 := by
  intro h; have hb := @h 7 model32Magma model32_isShelf model32_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_21 : FinImplies Eq270 Eq46 := (atomic_270_2.toFin.trans atomic_2_46.toFin)
theorem q_63_22 : ¬ FinImplies Eq270 Eq47 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_23 : ¬ FinImplies Eq270 Eq48 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_24 : ¬ FinImplies Eq270 Eq51 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_25 : ¬ FinImplies Eq270 Eq52 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_26 : ¬ FinImplies Eq270 Eq54 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_27 : ¬ FinImplies Eq270 Eq61 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_28 : ¬ FinImplies Eq270 Eq62 := by
  intro h; have hb := @h 7 model32Magma model32_isShelf model32_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_29 : ¬ FinImplies Eq270 Eq64 := by
  intro h; have hb := @h 7 model32Magma model32_isShelf model32_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_30 : ¬ FinImplies Eq270 Eq71 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_31 : ¬ FinImplies Eq270 Eq72 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_32 : ¬ FinImplies Eq270 Eq74 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_33 : ¬ FinImplies Eq270 Eq100 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_34 : ¬ FinImplies Eq270 Eq101 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_35 : ¬ FinImplies Eq270 Eq103 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_36 : ¬ FinImplies Eq270 Eq116 := by
  intro h; have hb := @h 7 model32Magma model32_isShelf model32_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_37 : ¬ FinImplies Eq270 Eq117 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_38 : ¬ FinImplies Eq270 Eq123 := by
  intro h; have hb := @h 7 model32Magma model32_isShelf model32_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_39 : ¬ FinImplies Eq270 Eq137 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_40 : ¬ FinImplies Eq270 Eq158 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_41 : ¬ FinImplies Eq270 Eq160 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_42 : ¬ FinImplies Eq270 Eq161 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_43 : ¬ FinImplies Eq270 Eq165 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_44 : ¬ FinImplies Eq270 Eq166 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_45 : FinImplies Eq270 Eq202 := ((atomic_270_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_63_46 : ¬ FinImplies Eq270 Eq204 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_47 : ¬ FinImplies Eq270 Eq205 := by
  intro h; have hb := @h 7 model32Magma model32_isShelf model32_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_48 : ¬ FinImplies Eq270 Eq207 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_49 : ¬ FinImplies Eq270 Eq208 := by
  intro h; have hb := @h 7 model32Magma model32_isShelf model32_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_50 : ¬ FinImplies Eq270 Eq210 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_51 : ¬ FinImplies Eq270 Eq217 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_52 : ¬ FinImplies Eq270 Eq220 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_53 : ¬ FinImplies Eq270 Eq223 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_54 : ¬ FinImplies Eq270 Eq227 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_55 : ¬ FinImplies Eq270 Eq230 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_56 : ¬ FinImplies Eq270 Eq237 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_57 : ¬ FinImplies Eq270 Eq256 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_58 : ¬ FinImplies Eq270 Eq259 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_59 : ¬ FinImplies Eq270 Eq262 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_60 : ¬ FinImplies Eq270 Eq263 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_61 : ¬ FinImplies Eq270 Eq265 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_62 : ¬ FinImplies Eq270 Eq269 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_63 : FinImplies Eq270 Eq270 := fun _ _ _ h => h
theorem q_63_64 : ¬ FinImplies Eq270 Eq272 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_65 : FinImplies Eq270 Eq306 := ((atomic_270_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_63_66 : ¬ FinImplies Eq270 Eq307 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_67 : ¬ FinImplies Eq270 Eq308 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_68 : ¬ FinImplies Eq270 Eq309 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_69 : ¬ FinImplies Eq270 Eq310 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_70 : ¬ FinImplies Eq270 Eq311 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_71 : ¬ FinImplies Eq270 Eq312 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_72 : ¬ FinImplies Eq270 Eq313 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_73 : ¬ FinImplies Eq270 Eq314 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_74 : ¬ FinImplies Eq270 Eq317 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_75 : ¬ FinImplies Eq270 Eq322 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_76 : ¬ FinImplies Eq270 Eq324 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_77 : FinImplies Eq270 Eq325 := (atomic_270_2.toFin.trans atomic_2_325.toFin)
theorem q_63_78 : ¬ FinImplies Eq270 Eq326 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_79 : ¬ FinImplies Eq270 Eq328 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_80 : ¬ FinImplies Eq270 Eq331 := by
  intro h; have hb := @h 7 model32Magma model32_isShelf model32_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_81 : ¬ FinImplies Eq270 Eq332 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_82 : ¬ FinImplies Eq270 Eq334 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_83 : ¬ FinImplies Eq270 Eq335 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_84 : FinImplies Eq270 Eq358 := ((atomic_270_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_63_85 : ¬ FinImplies Eq270 Eq359 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_86 : ¬ FinImplies Eq270 Eq360 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_87 : ¬ FinImplies Eq270 Eq361 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_88 : ¬ FinImplies Eq270 Eq362 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_89 : ¬ FinImplies Eq270 Eq363 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_90 : ¬ FinImplies Eq270 Eq364 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_91 : ¬ FinImplies Eq270 Eq365 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_92 : ¬ FinImplies Eq270 Eq366 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_93 : ¬ FinImplies Eq270 Eq367 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_94 : ¬ FinImplies Eq270 Eq369 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_95 : ¬ FinImplies Eq270 Eq370 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_96 : ¬ FinImplies Eq270 Eq371 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_97 : FinImplies Eq270 Eq374 := (atomic_270_2.toFin.trans atomic_2_374.toFin)
theorem q_63_98 : ¬ FinImplies Eq270 Eq377 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_99 : ¬ FinImplies Eq270 Eq378 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_100 : ¬ FinImplies Eq270 Eq380 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_101 : ¬ FinImplies Eq270 Eq383 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_102 : ¬ FinImplies Eq270 Eq384 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_63_103 : ¬ FinImplies Eq270 Eq394 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq270 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_0 : FinImplies Eq272 Eq0 := (((atomic_272_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_64_1 : ¬ FinImplies Eq272 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_2 : FinImplies Eq272 Eq2 := atomic_272_2.toFin
theorem q_64_3 : ¬ FinImplies Eq272 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_4 : ¬ FinImplies Eq272 Eq4 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_5 : FinImplies Eq272 Eq7 := (atomic_272_2.toFin.trans atomic_2_7.toFin)
theorem q_64_6 : ¬ FinImplies Eq272 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_7 : ¬ FinImplies Eq272 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_8 : ¬ FinImplies Eq272 Eq12 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_9 : ¬ FinImplies Eq272 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_10 : ¬ FinImplies Eq272 Eq15 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_11 : FinImplies Eq272 Eq22 := (atomic_272_2.toFin.trans atomic_2_22.toFin)
theorem q_64_12 : ¬ FinImplies Eq272 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_13 : ¬ FinImplies Eq272 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_14 : ¬ FinImplies Eq272 Eq27 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_15 : ¬ FinImplies Eq272 Eq30 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_16 : ¬ FinImplies Eq272 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_17 : ¬ FinImplies Eq272 Eq38 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_18 : ¬ FinImplies Eq272 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_19 : ¬ FinImplies Eq272 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_20 : ¬ FinImplies Eq272 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_21 : FinImplies Eq272 Eq46 := (atomic_272_2.toFin.trans atomic_2_46.toFin)
theorem q_64_22 : ¬ FinImplies Eq272 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_23 : ¬ FinImplies Eq272 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_24 : ¬ FinImplies Eq272 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_25 : ¬ FinImplies Eq272 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_26 : ¬ FinImplies Eq272 Eq54 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_27 : ¬ FinImplies Eq272 Eq61 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_28 : ¬ FinImplies Eq272 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_29 : ¬ FinImplies Eq272 Eq64 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_30 : ¬ FinImplies Eq272 Eq71 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_31 : ¬ FinImplies Eq272 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_32 : ¬ FinImplies Eq272 Eq74 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_33 : ¬ FinImplies Eq272 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_34 : ¬ FinImplies Eq272 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_35 : ¬ FinImplies Eq272 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_36 : ¬ FinImplies Eq272 Eq116 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_37 : ¬ FinImplies Eq272 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_38 : ¬ FinImplies Eq272 Eq123 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_39 : ¬ FinImplies Eq272 Eq137 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_40 : ¬ FinImplies Eq272 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_41 : ¬ FinImplies Eq272 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_42 : ¬ FinImplies Eq272 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_43 : ¬ FinImplies Eq272 Eq165 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_44 : ¬ FinImplies Eq272 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_45 : FinImplies Eq272 Eq202 := ((atomic_272_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_64_46 : ¬ FinImplies Eq272 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_47 : ¬ FinImplies Eq272 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_48 : ¬ FinImplies Eq272 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_49 : ¬ FinImplies Eq272 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_50 : ¬ FinImplies Eq272 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_51 : ¬ FinImplies Eq272 Eq217 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_52 : FinImplies Eq272 Eq220 := atomic_272_220.toFin
theorem q_64_53 : ¬ FinImplies Eq272 Eq223 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_54 : ¬ FinImplies Eq272 Eq227 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_55 : ¬ FinImplies Eq272 Eq230 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_56 : ¬ FinImplies Eq272 Eq237 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_57 : ¬ FinImplies Eq272 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_58 : ¬ FinImplies Eq272 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_59 : ¬ FinImplies Eq272 Eq262 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_60 : ¬ FinImplies Eq272 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_61 : ¬ FinImplies Eq272 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_62 : ¬ FinImplies Eq272 Eq269 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_63 : ¬ FinImplies Eq272 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_64 : FinImplies Eq272 Eq272 := fun _ _ _ h => h
theorem q_64_65 : FinImplies Eq272 Eq306 := ((atomic_272_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_64_66 : ¬ FinImplies Eq272 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_67 : ¬ FinImplies Eq272 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_68 : ¬ FinImplies Eq272 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_69 : ¬ FinImplies Eq272 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_70 : ¬ FinImplies Eq272 Eq311 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_71 : ¬ FinImplies Eq272 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_72 : ¬ FinImplies Eq272 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_73 : ¬ FinImplies Eq272 Eq314 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_74 : ¬ FinImplies Eq272 Eq317 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_75 : ¬ FinImplies Eq272 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_76 : ¬ FinImplies Eq272 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_77 : FinImplies Eq272 Eq325 := (atomic_272_2.toFin.trans atomic_2_325.toFin)
theorem q_64_78 : ¬ FinImplies Eq272 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_79 : ¬ FinImplies Eq272 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_80 : ¬ FinImplies Eq272 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_81 : ¬ FinImplies Eq272 Eq332 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_82 : ¬ FinImplies Eq272 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_83 : ¬ FinImplies Eq272 Eq335 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_84 : FinImplies Eq272 Eq358 := ((atomic_272_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_64_85 : ¬ FinImplies Eq272 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_86 : ¬ FinImplies Eq272 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_87 : ¬ FinImplies Eq272 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_88 : ¬ FinImplies Eq272 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_89 : ¬ FinImplies Eq272 Eq363 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_90 : ¬ FinImplies Eq272 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_91 : ¬ FinImplies Eq272 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_92 : ¬ FinImplies Eq272 Eq366 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_93 : ¬ FinImplies Eq272 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_94 : ¬ FinImplies Eq272 Eq369 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_95 : ¬ FinImplies Eq272 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_64_96 : ¬ FinImplies Eq272 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_97 : FinImplies Eq272 Eq374 := (atomic_272_2.toFin.trans atomic_2_374.toFin)
theorem q_64_98 : ¬ FinImplies Eq272 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_99 : ¬ FinImplies Eq272 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_100 : ¬ FinImplies Eq272 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_101 : ¬ FinImplies Eq272 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_102 : ¬ FinImplies Eq272 Eq384 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_64_103 : ¬ FinImplies Eq272 Eq394 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq272 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_0 : FinImplies Eq306 Eq0 := atomic_306_0.toFin
theorem q_65_1 : ¬ FinImplies Eq306 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_2 : ¬ FinImplies Eq306 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_3 : ¬ FinImplies Eq306 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_4 : ¬ FinImplies Eq306 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_5 : ¬ FinImplies Eq306 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_6 : ¬ FinImplies Eq306 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_7 : ¬ FinImplies Eq306 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_8 : ¬ FinImplies Eq306 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_9 : ¬ FinImplies Eq306 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_10 : ¬ FinImplies Eq306 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_11 : ¬ FinImplies Eq306 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_12 : ¬ FinImplies Eq306 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_13 : ¬ FinImplies Eq306 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_14 : ¬ FinImplies Eq306 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_15 : ¬ FinImplies Eq306 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_16 : ¬ FinImplies Eq306 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_17 : ¬ FinImplies Eq306 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_18 : ¬ FinImplies Eq306 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_19 : ¬ FinImplies Eq306 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_20 : ¬ FinImplies Eq306 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_21 : ¬ FinImplies Eq306 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_22 : ¬ FinImplies Eq306 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_23 : ¬ FinImplies Eq306 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_24 : ¬ FinImplies Eq306 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_25 : ¬ FinImplies Eq306 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_26 : ¬ FinImplies Eq306 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_27 : ¬ FinImplies Eq306 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_28 : ¬ FinImplies Eq306 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_29 : ¬ FinImplies Eq306 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_30 : ¬ FinImplies Eq306 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_31 : ¬ FinImplies Eq306 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_32 : ¬ FinImplies Eq306 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_33 : ¬ FinImplies Eq306 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_34 : ¬ FinImplies Eq306 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_35 : ¬ FinImplies Eq306 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_36 : ¬ FinImplies Eq306 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_37 : ¬ FinImplies Eq306 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_38 : ¬ FinImplies Eq306 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_39 : ¬ FinImplies Eq306 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_40 : ¬ FinImplies Eq306 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_41 : ¬ FinImplies Eq306 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_42 : ¬ FinImplies Eq306 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_43 : ¬ FinImplies Eq306 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_44 : ¬ FinImplies Eq306 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_45 : ¬ FinImplies Eq306 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_46 : ¬ FinImplies Eq306 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_47 : ¬ FinImplies Eq306 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_48 : ¬ FinImplies Eq306 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_49 : ¬ FinImplies Eq306 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_50 : ¬ FinImplies Eq306 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_51 : ¬ FinImplies Eq306 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_52 : ¬ FinImplies Eq306 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_53 : ¬ FinImplies Eq306 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_54 : ¬ FinImplies Eq306 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_55 : ¬ FinImplies Eq306 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_56 : ¬ FinImplies Eq306 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_57 : ¬ FinImplies Eq306 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_58 : ¬ FinImplies Eq306 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_59 : ¬ FinImplies Eq306 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_60 : ¬ FinImplies Eq306 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_61 : ¬ FinImplies Eq306 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_62 : ¬ FinImplies Eq306 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_63 : ¬ FinImplies Eq306 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_64 : ¬ FinImplies Eq306 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_65 : FinImplies Eq306 Eq306 := fun _ _ _ h => h
theorem q_65_66 : ¬ FinImplies Eq306 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_67 : ¬ FinImplies Eq306 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_68 : ¬ FinImplies Eq306 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_69 : ¬ FinImplies Eq306 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_70 : ¬ FinImplies Eq306 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_71 : ¬ FinImplies Eq306 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_72 : ¬ FinImplies Eq306 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_73 : ¬ FinImplies Eq306 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_74 : ¬ FinImplies Eq306 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_75 : ¬ FinImplies Eq306 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_76 : ¬ FinImplies Eq306 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_77 : ¬ FinImplies Eq306 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_78 : ¬ FinImplies Eq306 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_79 : ¬ FinImplies Eq306 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_80 : ¬ FinImplies Eq306 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_81 : ¬ FinImplies Eq306 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_82 : ¬ FinImplies Eq306 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_83 : ¬ FinImplies Eq306 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_84 : ¬ FinImplies Eq306 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq306 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_85 : ¬ FinImplies Eq306 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_86 : ¬ FinImplies Eq306 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_87 : ¬ FinImplies Eq306 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_88 : ¬ FinImplies Eq306 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_89 : ¬ FinImplies Eq306 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_90 : ¬ FinImplies Eq306 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_91 : ¬ FinImplies Eq306 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_92 : ¬ FinImplies Eq306 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_93 : ¬ FinImplies Eq306 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_94 : ¬ FinImplies Eq306 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_95 : ¬ FinImplies Eq306 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_96 : ¬ FinImplies Eq306 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_97 : ¬ FinImplies Eq306 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq306 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_98 : ¬ FinImplies Eq306 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_99 : ¬ FinImplies Eq306 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_100 : ¬ FinImplies Eq306 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_65_101 : ¬ FinImplies Eq306 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_102 : ¬ FinImplies Eq306 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq306 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_65_103 : ¬ FinImplies Eq306 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq306 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_0 : FinImplies Eq307 Eq0 := (atomic_307_306.toFin.trans atomic_306_0.toFin)
theorem q_66_1 : ¬ FinImplies Eq307 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_2 : ¬ FinImplies Eq307 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_3 : ¬ FinImplies Eq307 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_4 : ¬ FinImplies Eq307 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_5 : ¬ FinImplies Eq307 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_6 : ¬ FinImplies Eq307 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_7 : ¬ FinImplies Eq307 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_8 : ¬ FinImplies Eq307 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_9 : ¬ FinImplies Eq307 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_10 : ¬ FinImplies Eq307 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_11 : ¬ FinImplies Eq307 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_12 : ¬ FinImplies Eq307 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_13 : ¬ FinImplies Eq307 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_14 : ¬ FinImplies Eq307 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_15 : ¬ FinImplies Eq307 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_16 : ¬ FinImplies Eq307 Eq37 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_17 : ¬ FinImplies Eq307 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_18 : ¬ FinImplies Eq307 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_19 : ¬ FinImplies Eq307 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_20 : ¬ FinImplies Eq307 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_21 : ¬ FinImplies Eq307 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_22 : ¬ FinImplies Eq307 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_23 : ¬ FinImplies Eq307 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_24 : ¬ FinImplies Eq307 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_25 : ¬ FinImplies Eq307 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_26 : ¬ FinImplies Eq307 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_27 : ¬ FinImplies Eq307 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_28 : ¬ FinImplies Eq307 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_29 : ¬ FinImplies Eq307 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_30 : ¬ FinImplies Eq307 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_31 : ¬ FinImplies Eq307 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_32 : ¬ FinImplies Eq307 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_33 : ¬ FinImplies Eq307 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_34 : ¬ FinImplies Eq307 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_35 : ¬ FinImplies Eq307 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_36 : ¬ FinImplies Eq307 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_37 : ¬ FinImplies Eq307 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_38 : ¬ FinImplies Eq307 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_39 : ¬ FinImplies Eq307 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_40 : ¬ FinImplies Eq307 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_41 : ¬ FinImplies Eq307 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_42 : ¬ FinImplies Eq307 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_43 : ¬ FinImplies Eq307 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_44 : ¬ FinImplies Eq307 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_45 : ¬ FinImplies Eq307 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_46 : ¬ FinImplies Eq307 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_47 : ¬ FinImplies Eq307 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_48 : ¬ FinImplies Eq307 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_49 : ¬ FinImplies Eq307 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_50 : ¬ FinImplies Eq307 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_51 : ¬ FinImplies Eq307 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_52 : ¬ FinImplies Eq307 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_53 : ¬ FinImplies Eq307 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_54 : ¬ FinImplies Eq307 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_55 : ¬ FinImplies Eq307 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_56 : ¬ FinImplies Eq307 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_57 : ¬ FinImplies Eq307 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_58 : ¬ FinImplies Eq307 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_59 : ¬ FinImplies Eq307 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_60 : ¬ FinImplies Eq307 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_61 : ¬ FinImplies Eq307 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_62 : ¬ FinImplies Eq307 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_63 : ¬ FinImplies Eq307 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_64 : ¬ FinImplies Eq307 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_65 : FinImplies Eq307 Eq306 := atomic_307_306.toFin
theorem q_66_66 : FinImplies Eq307 Eq307 := fun _ _ _ h => h
theorem q_66_67 : ¬ FinImplies Eq307 Eq308 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_68 : ¬ FinImplies Eq307 Eq309 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_69 : ¬ FinImplies Eq307 Eq310 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_70 : ¬ FinImplies Eq307 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_71 : ¬ FinImplies Eq307 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_72 : ¬ FinImplies Eq307 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_73 : ¬ FinImplies Eq307 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_74 : ¬ FinImplies Eq307 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_75 : ¬ FinImplies Eq307 Eq322 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_76 : ¬ FinImplies Eq307 Eq324 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq307 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_77 : ¬ FinImplies Eq307 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq307 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_78 : ¬ FinImplies Eq307 Eq326 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq307 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_79 : ¬ FinImplies Eq307 Eq328 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_80 : ¬ FinImplies Eq307 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_81 : ¬ FinImplies Eq307 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_82 : ¬ FinImplies Eq307 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_83 : ¬ FinImplies Eq307 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_84 : ¬ FinImplies Eq307 Eq358 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq307 ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_85 : ¬ FinImplies Eq307 Eq359 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_86 : ¬ FinImplies Eq307 Eq360 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_87 : ¬ FinImplies Eq307 Eq361 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_88 : ¬ FinImplies Eq307 Eq362 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_89 : ¬ FinImplies Eq307 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_90 : ¬ FinImplies Eq307 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_91 : ¬ FinImplies Eq307 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_92 : ¬ FinImplies Eq307 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_93 : ¬ FinImplies Eq307 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_94 : ¬ FinImplies Eq307 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_95 : ¬ FinImplies Eq307 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_96 : ¬ FinImplies Eq307 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_97 : ¬ FinImplies Eq307 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq307 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_98 : ¬ FinImplies Eq307 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_66_99 : ¬ FinImplies Eq307 Eq378 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_100 : ¬ FinImplies Eq307 Eq380 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq307 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_66_101 : ¬ FinImplies Eq307 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_102 : ¬ FinImplies Eq307 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_66_103 : ¬ FinImplies Eq307 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq307 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_0 : FinImplies Eq308 Eq0 := (atomic_308_306.toFin.trans atomic_306_0.toFin)
theorem q_67_1 : ¬ FinImplies Eq308 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_2 : ¬ FinImplies Eq308 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_3 : ¬ FinImplies Eq308 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_4 : ¬ FinImplies Eq308 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_5 : ¬ FinImplies Eq308 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_6 : ¬ FinImplies Eq308 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_7 : ¬ FinImplies Eq308 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_8 : ¬ FinImplies Eq308 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_9 : ¬ FinImplies Eq308 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_10 : ¬ FinImplies Eq308 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_11 : ¬ FinImplies Eq308 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_12 : ¬ FinImplies Eq308 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_13 : ¬ FinImplies Eq308 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_14 : ¬ FinImplies Eq308 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_15 : ¬ FinImplies Eq308 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_16 : ¬ FinImplies Eq308 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_17 : ¬ FinImplies Eq308 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_18 : ¬ FinImplies Eq308 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_19 : ¬ FinImplies Eq308 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_20 : ¬ FinImplies Eq308 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_21 : ¬ FinImplies Eq308 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_22 : ¬ FinImplies Eq308 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_23 : ¬ FinImplies Eq308 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_24 : ¬ FinImplies Eq308 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_25 : ¬ FinImplies Eq308 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_26 : ¬ FinImplies Eq308 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_27 : ¬ FinImplies Eq308 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_28 : ¬ FinImplies Eq308 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_29 : ¬ FinImplies Eq308 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_30 : ¬ FinImplies Eq308 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_31 : ¬ FinImplies Eq308 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_32 : ¬ FinImplies Eq308 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_33 : ¬ FinImplies Eq308 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_34 : ¬ FinImplies Eq308 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_35 : ¬ FinImplies Eq308 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_36 : ¬ FinImplies Eq308 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_37 : ¬ FinImplies Eq308 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_38 : ¬ FinImplies Eq308 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_39 : ¬ FinImplies Eq308 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_40 : ¬ FinImplies Eq308 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_41 : ¬ FinImplies Eq308 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_42 : ¬ FinImplies Eq308 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_43 : ¬ FinImplies Eq308 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_44 : ¬ FinImplies Eq308 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_45 : ¬ FinImplies Eq308 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_46 : ¬ FinImplies Eq308 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_47 : ¬ FinImplies Eq308 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_48 : ¬ FinImplies Eq308 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_49 : ¬ FinImplies Eq308 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_50 : ¬ FinImplies Eq308 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_51 : ¬ FinImplies Eq308 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_52 : ¬ FinImplies Eq308 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_53 : ¬ FinImplies Eq308 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_54 : ¬ FinImplies Eq308 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_55 : ¬ FinImplies Eq308 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_56 : ¬ FinImplies Eq308 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_57 : ¬ FinImplies Eq308 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_58 : ¬ FinImplies Eq308 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_59 : ¬ FinImplies Eq308 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_60 : ¬ FinImplies Eq308 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_61 : ¬ FinImplies Eq308 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_62 : ¬ FinImplies Eq308 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_63 : ¬ FinImplies Eq308 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_64 : ¬ FinImplies Eq308 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_65 : FinImplies Eq308 Eq306 := atomic_308_306.toFin
theorem q_67_66 : ¬ FinImplies Eq308 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_67 : FinImplies Eq308 Eq308 := fun _ _ _ h => h
theorem q_67_68 : ¬ FinImplies Eq308 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_69 : ¬ FinImplies Eq308 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_70 : ¬ FinImplies Eq308 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_71 : ¬ FinImplies Eq308 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_72 : ¬ FinImplies Eq308 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_73 : ¬ FinImplies Eq308 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_74 : ¬ FinImplies Eq308 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_75 : ¬ FinImplies Eq308 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq308 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_76 : ¬ FinImplies Eq308 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_77 : ¬ FinImplies Eq308 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_78 : ¬ FinImplies Eq308 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_79 : ¬ FinImplies Eq308 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_80 : ¬ FinImplies Eq308 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_81 : ¬ FinImplies Eq308 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_82 : ¬ FinImplies Eq308 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_83 : ¬ FinImplies Eq308 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_84 : ¬ FinImplies Eq308 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_85 : ¬ FinImplies Eq308 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_86 : ¬ FinImplies Eq308 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_87 : ¬ FinImplies Eq308 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_88 : ¬ FinImplies Eq308 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_89 : ¬ FinImplies Eq308 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_90 : ¬ FinImplies Eq308 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_91 : ¬ FinImplies Eq308 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_92 : ¬ FinImplies Eq308 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_93 : ¬ FinImplies Eq308 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_94 : ¬ FinImplies Eq308 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_95 : ¬ FinImplies Eq308 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_96 : ¬ FinImplies Eq308 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_67_97 : ¬ FinImplies Eq308 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_98 : ¬ FinImplies Eq308 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_99 : ¬ FinImplies Eq308 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_100 : ¬ FinImplies Eq308 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_101 : ¬ FinImplies Eq308 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_102 : ¬ FinImplies Eq308 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_67_103 : ¬ FinImplies Eq308 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq308 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_62 (cj : Fin 104) : Bool :=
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

def qRowBool_63 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_64 (cj : Fin 104) : Bool :=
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

def qRowBool_65 (cj : Fin 104) : Bool :=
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

def qRowBool_66 (cj : Fin 104) : Bool :=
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

def qRowBool_67 (cj : Fin 104) : Bool :=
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
