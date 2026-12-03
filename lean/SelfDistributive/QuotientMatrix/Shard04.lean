module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 04 (classes 28..34, 728 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_28_0 : FinImplies Eq62 Eq0 := (((atomic_62_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_28_1 : ¬ FinImplies Eq62 Eq1 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_2 : FinImplies Eq62 Eq2 := atomic_62_2.toFin
theorem q_28_3 : ¬ FinImplies Eq62 Eq3 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_4 : ¬ FinImplies Eq62 Eq4 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_5 : FinImplies Eq62 Eq7 := (atomic_62_2.toFin.trans atomic_2_7.toFin)
theorem q_28_6 : ¬ FinImplies Eq62 Eq8 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_7 : ¬ FinImplies Eq62 Eq9 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_8 : ¬ FinImplies Eq62 Eq12 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_9 : ¬ FinImplies Eq62 Eq13 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_10 : ¬ FinImplies Eq62 Eq15 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_11 : FinImplies Eq62 Eq22 := (atomic_62_2.toFin.trans atomic_2_22.toFin)
theorem q_28_12 : ¬ FinImplies Eq62 Eq24 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_13 : ¬ FinImplies Eq62 Eq25 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_14 : ¬ FinImplies Eq62 Eq27 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_15 : ¬ FinImplies Eq62 Eq30 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_16 : ¬ FinImplies Eq62 Eq37 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_17 : ¬ FinImplies Eq62 Eq38 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_18 : ¬ FinImplies Eq62 Eq39 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_19 : ¬ FinImplies Eq62 Eq40 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_20 : ¬ FinImplies Eq62 Eq42 := by
  intro h; have hb := @h 7 model30Magma model30_isShelf model30_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_21 : FinImplies Eq62 Eq46 := (atomic_62_2.toFin.trans atomic_2_46.toFin)
theorem q_28_22 : ¬ FinImplies Eq62 Eq47 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_23 : ¬ FinImplies Eq62 Eq48 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_24 : ¬ FinImplies Eq62 Eq51 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_25 : ¬ FinImplies Eq62 Eq52 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_26 : ¬ FinImplies Eq62 Eq54 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_27 : ¬ FinImplies Eq62 Eq61 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_28 : FinImplies Eq62 Eq62 := fun _ _ _ h => h
theorem q_28_29 : ¬ FinImplies Eq62 Eq64 := by
  intro h; have hb := @h 7 model30Magma model30_isShelf model30_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_30 : ¬ FinImplies Eq62 Eq71 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_31 : ¬ FinImplies Eq62 Eq72 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_32 : ¬ FinImplies Eq62 Eq74 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_33 : ¬ FinImplies Eq62 Eq100 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_34 : ¬ FinImplies Eq62 Eq101 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_35 : ¬ FinImplies Eq62 Eq103 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_36 : ¬ FinImplies Eq62 Eq116 := by
  intro h; have hb := @h 7 model30Magma model30_isShelf model30_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_37 : ¬ FinImplies Eq62 Eq117 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_38 : ¬ FinImplies Eq62 Eq123 := by
  intro h; have hb := @h 7 model30Magma model30_isShelf model30_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_39 : ¬ FinImplies Eq62 Eq137 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_40 : ¬ FinImplies Eq62 Eq158 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_41 : ¬ FinImplies Eq62 Eq160 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_42 : ¬ FinImplies Eq62 Eq161 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_43 : ¬ FinImplies Eq62 Eq165 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_44 : ¬ FinImplies Eq62 Eq166 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_45 : FinImplies Eq62 Eq202 := ((atomic_62_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_28_46 : ¬ FinImplies Eq62 Eq204 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_47 : ¬ FinImplies Eq62 Eq205 := by
  intro h; have hb := @h 7 model30Magma model30_isShelf model30_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_48 : ¬ FinImplies Eq62 Eq207 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_49 : ¬ FinImplies Eq62 Eq208 := by
  intro h; have hb := @h 7 model30Magma model30_isShelf model30_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_50 : ¬ FinImplies Eq62 Eq210 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_51 : ¬ FinImplies Eq62 Eq217 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_52 : ¬ FinImplies Eq62 Eq220 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_53 : ¬ FinImplies Eq62 Eq223 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_54 : ¬ FinImplies Eq62 Eq227 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_55 : ¬ FinImplies Eq62 Eq230 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_56 : ¬ FinImplies Eq62 Eq237 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_57 : ¬ FinImplies Eq62 Eq256 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_58 : ¬ FinImplies Eq62 Eq259 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_59 : ¬ FinImplies Eq62 Eq262 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_60 : ¬ FinImplies Eq62 Eq263 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_61 : ¬ FinImplies Eq62 Eq265 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_62 : ¬ FinImplies Eq62 Eq269 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_63 : ¬ FinImplies Eq62 Eq270 := by
  intro h; have hb := @h 7 model30Magma model30_isShelf model30_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_64 : ¬ FinImplies Eq62 Eq272 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_65 : FinImplies Eq62 Eq306 := ((atomic_62_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_28_66 : ¬ FinImplies Eq62 Eq307 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_67 : ¬ FinImplies Eq62 Eq308 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_68 : ¬ FinImplies Eq62 Eq309 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_69 : ¬ FinImplies Eq62 Eq310 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_70 : ¬ FinImplies Eq62 Eq311 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_71 : ¬ FinImplies Eq62 Eq312 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_72 : ¬ FinImplies Eq62 Eq313 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_73 : ¬ FinImplies Eq62 Eq314 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_74 : ¬ FinImplies Eq62 Eq317 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_75 : ¬ FinImplies Eq62 Eq322 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_76 : ¬ FinImplies Eq62 Eq324 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_77 : FinImplies Eq62 Eq325 := (atomic_62_2.toFin.trans atomic_2_325.toFin)
theorem q_28_78 : ¬ FinImplies Eq62 Eq326 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_79 : ¬ FinImplies Eq62 Eq328 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_80 : ¬ FinImplies Eq62 Eq331 := by
  intro h; have hb := @h 7 model30Magma model30_isShelf model30_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_81 : ¬ FinImplies Eq62 Eq332 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_82 : ¬ FinImplies Eq62 Eq334 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_83 : ¬ FinImplies Eq62 Eq335 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_84 : FinImplies Eq62 Eq358 := ((atomic_62_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_28_85 : ¬ FinImplies Eq62 Eq359 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_86 : ¬ FinImplies Eq62 Eq360 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_87 : ¬ FinImplies Eq62 Eq361 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_88 : ¬ FinImplies Eq62 Eq362 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_89 : ¬ FinImplies Eq62 Eq363 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_90 : ¬ FinImplies Eq62 Eq364 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_91 : ¬ FinImplies Eq62 Eq365 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_92 : ¬ FinImplies Eq62 Eq366 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_93 : ¬ FinImplies Eq62 Eq367 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_94 : ¬ FinImplies Eq62 Eq369 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_95 : ¬ FinImplies Eq62 Eq370 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_96 : ¬ FinImplies Eq62 Eq371 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_97 : FinImplies Eq62 Eq374 := (atomic_62_2.toFin.trans atomic_2_374.toFin)
theorem q_28_98 : ¬ FinImplies Eq62 Eq377 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_99 : ¬ FinImplies Eq62 Eq378 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_100 : ¬ FinImplies Eq62 Eq380 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_101 : ¬ FinImplies Eq62 Eq383 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_102 : ¬ FinImplies Eq62 Eq384 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_28_103 : ¬ FinImplies Eq62 Eq394 := by
  intro h; have hb := @h 5 model23Magma model23_isShelf model23_sat_Eq62 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_0 : FinImplies Eq64 Eq0 := ((atomic_64_46.toFin.trans atomic_46_358.toFin).trans atomic_358_0.toFin)
theorem q_29_1 : ¬ FinImplies Eq64 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_2 : ¬ FinImplies Eq64 Eq2 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_3 : ¬ FinImplies Eq64 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_4 : ¬ FinImplies Eq64 Eq4 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_5 : ¬ FinImplies Eq64 Eq7 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_6 : ¬ FinImplies Eq64 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_7 : ¬ FinImplies Eq64 Eq9 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_8 : ¬ FinImplies Eq64 Eq12 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_9 : ¬ FinImplies Eq64 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_10 : ¬ FinImplies Eq64 Eq15 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_11 : ¬ FinImplies Eq64 Eq22 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_12 : ¬ FinImplies Eq64 Eq24 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_13 : ¬ FinImplies Eq64 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_14 : ¬ FinImplies Eq64 Eq27 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_15 : ¬ FinImplies Eq64 Eq30 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_16 : ¬ FinImplies Eq64 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_17 : ¬ FinImplies Eq64 Eq38 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_18 : ¬ FinImplies Eq64 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_19 : ¬ FinImplies Eq64 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_20 : ¬ FinImplies Eq64 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_21 : FinImplies Eq64 Eq46 := atomic_64_46.toFin
theorem q_29_22 : ¬ FinImplies Eq64 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_23 : ¬ FinImplies Eq64 Eq48 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_24 : ¬ FinImplies Eq64 Eq51 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_25 : ¬ FinImplies Eq64 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_26 : ¬ FinImplies Eq64 Eq54 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_27 : ¬ FinImplies Eq64 Eq61 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_28 : ¬ FinImplies Eq64 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_29 : FinImplies Eq64 Eq64 := fun _ _ _ h => h
theorem q_29_30 : ¬ FinImplies Eq64 Eq71 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_31 : ¬ FinImplies Eq64 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_32 : ¬ FinImplies Eq64 Eq74 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_33 : ¬ FinImplies Eq64 Eq100 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_34 : ¬ FinImplies Eq64 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_35 : ¬ FinImplies Eq64 Eq103 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_36 : ¬ FinImplies Eq64 Eq116 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_37 : ¬ FinImplies Eq64 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_38 : ¬ FinImplies Eq64 Eq123 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_39 : ¬ FinImplies Eq64 Eq137 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_40 : ¬ FinImplies Eq64 Eq158 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_41 : ¬ FinImplies Eq64 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_42 : ¬ FinImplies Eq64 Eq161 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_43 : ¬ FinImplies Eq64 Eq165 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_44 : ¬ FinImplies Eq64 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_45 : ¬ FinImplies Eq64 Eq202 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_46 : ¬ FinImplies Eq64 Eq204 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_47 : ¬ FinImplies Eq64 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_48 : ¬ FinImplies Eq64 Eq207 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_49 : ¬ FinImplies Eq64 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_50 : ¬ FinImplies Eq64 Eq210 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_51 : ¬ FinImplies Eq64 Eq217 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_52 : ¬ FinImplies Eq64 Eq220 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_53 : ¬ FinImplies Eq64 Eq223 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_54 : ¬ FinImplies Eq64 Eq227 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_55 : ¬ FinImplies Eq64 Eq230 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_56 : ¬ FinImplies Eq64 Eq237 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_57 : ¬ FinImplies Eq64 Eq256 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_58 : ¬ FinImplies Eq64 Eq259 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_59 : ¬ FinImplies Eq64 Eq262 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_60 : ¬ FinImplies Eq64 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_61 : ¬ FinImplies Eq64 Eq265 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_62 : ¬ FinImplies Eq64 Eq269 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_63 : ¬ FinImplies Eq64 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_64 : ¬ FinImplies Eq64 Eq272 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_65 : ¬ FinImplies Eq64 Eq306 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_66 : ¬ FinImplies Eq64 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_67 : ¬ FinImplies Eq64 Eq308 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_68 : ¬ FinImplies Eq64 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_69 : ¬ FinImplies Eq64 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_70 : ¬ FinImplies Eq64 Eq311 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_71 : ¬ FinImplies Eq64 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_72 : ¬ FinImplies Eq64 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_73 : ¬ FinImplies Eq64 Eq314 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_74 : ¬ FinImplies Eq64 Eq317 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_75 : ¬ FinImplies Eq64 Eq322 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_76 : ¬ FinImplies Eq64 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_77 : ¬ FinImplies Eq64 Eq325 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_78 : ¬ FinImplies Eq64 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_79 : ¬ FinImplies Eq64 Eq328 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_80 : ¬ FinImplies Eq64 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_81 : ¬ FinImplies Eq64 Eq332 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_82 : ¬ FinImplies Eq64 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_83 : ¬ FinImplies Eq64 Eq335 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_84 : FinImplies Eq64 Eq358 := (atomic_64_46.toFin.trans atomic_46_358.toFin)
theorem q_29_85 : ¬ FinImplies Eq64 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_86 : ¬ FinImplies Eq64 Eq360 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_87 : ¬ FinImplies Eq64 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_88 : ¬ FinImplies Eq64 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_89 : ¬ FinImplies Eq64 Eq363 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_90 : ¬ FinImplies Eq64 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_91 : ¬ FinImplies Eq64 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_92 : ¬ FinImplies Eq64 Eq366 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_93 : ¬ FinImplies Eq64 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_94 : ¬ FinImplies Eq64 Eq369 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_95 : ¬ FinImplies Eq64 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_96 : ¬ FinImplies Eq64 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_97 : FinImplies Eq64 Eq374 := atomic_64_374.toFin
theorem q_29_98 : ¬ FinImplies Eq64 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_29_99 : ¬ FinImplies Eq64 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_100 : ¬ FinImplies Eq64 Eq380 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_29_101 : ¬ FinImplies Eq64 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_102 : ¬ FinImplies Eq64 Eq384 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq64 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_29_103 : ¬ FinImplies Eq64 Eq394 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq64 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_0 : FinImplies Eq71 Eq0 := (((atomic_71_54.toFin.trans atomic_54_46.toFin).trans atomic_46_358.toFin).trans atomic_358_0.toFin)
theorem q_30_1 : ¬ FinImplies Eq71 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_2 : ¬ FinImplies Eq71 Eq2 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_3 : ¬ FinImplies Eq71 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_4 : ¬ FinImplies Eq71 Eq4 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_5 : ¬ FinImplies Eq71 Eq7 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_6 : ¬ FinImplies Eq71 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_7 : ¬ FinImplies Eq71 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_8 : ¬ FinImplies Eq71 Eq12 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_9 : ¬ FinImplies Eq71 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_10 : ¬ FinImplies Eq71 Eq15 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_11 : ¬ FinImplies Eq71 Eq22 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_12 : ¬ FinImplies Eq71 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_13 : ¬ FinImplies Eq71 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_14 : ¬ FinImplies Eq71 Eq27 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_15 : ¬ FinImplies Eq71 Eq30 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_16 : ¬ FinImplies Eq71 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_17 : ¬ FinImplies Eq71 Eq38 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_18 : ¬ FinImplies Eq71 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_19 : ¬ FinImplies Eq71 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_20 : ¬ FinImplies Eq71 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_21 : FinImplies Eq71 Eq46 := (atomic_71_54.toFin.trans atomic_54_46.toFin)
theorem q_30_22 : ¬ FinImplies Eq71 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_23 : ¬ FinImplies Eq71 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_24 : ¬ FinImplies Eq71 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_25 : ¬ FinImplies Eq71 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_26 : FinImplies Eq71 Eq54 := atomic_71_54.toFin
theorem q_30_27 : ¬ FinImplies Eq71 Eq61 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_28 : ¬ FinImplies Eq71 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_29 : ¬ FinImplies Eq71 Eq64 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_30 : FinImplies Eq71 Eq71 := fun _ _ _ h => h
theorem q_30_31 : ¬ FinImplies Eq71 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_32 : ¬ FinImplies Eq71 Eq74 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_33 : ¬ FinImplies Eq71 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_34 : ¬ FinImplies Eq71 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_35 : ¬ FinImplies Eq71 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_36 : ¬ FinImplies Eq71 Eq116 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_37 : ¬ FinImplies Eq71 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_38 : ¬ FinImplies Eq71 Eq123 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_39 : ¬ FinImplies Eq71 Eq137 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_40 : ¬ FinImplies Eq71 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_41 : ¬ FinImplies Eq71 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_42 : ¬ FinImplies Eq71 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_43 : ¬ FinImplies Eq71 Eq165 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_44 : ¬ FinImplies Eq71 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_45 : ¬ FinImplies Eq71 Eq202 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_46 : ¬ FinImplies Eq71 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_47 : ¬ FinImplies Eq71 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_48 : ¬ FinImplies Eq71 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_49 : ¬ FinImplies Eq71 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_50 : ¬ FinImplies Eq71 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_51 : ¬ FinImplies Eq71 Eq217 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_52 : ¬ FinImplies Eq71 Eq220 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_53 : ¬ FinImplies Eq71 Eq223 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_54 : ¬ FinImplies Eq71 Eq227 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_55 : ¬ FinImplies Eq71 Eq230 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_56 : ¬ FinImplies Eq71 Eq237 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_57 : ¬ FinImplies Eq71 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_58 : ¬ FinImplies Eq71 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_59 : ¬ FinImplies Eq71 Eq262 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_60 : ¬ FinImplies Eq71 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_61 : ¬ FinImplies Eq71 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_62 : ¬ FinImplies Eq71 Eq269 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_63 : ¬ FinImplies Eq71 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_64 : ¬ FinImplies Eq71 Eq272 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_65 : ¬ FinImplies Eq71 Eq306 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_66 : ¬ FinImplies Eq71 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_67 : ¬ FinImplies Eq71 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_68 : ¬ FinImplies Eq71 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_69 : ¬ FinImplies Eq71 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_70 : ¬ FinImplies Eq71 Eq311 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_71 : ¬ FinImplies Eq71 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_72 : ¬ FinImplies Eq71 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_73 : ¬ FinImplies Eq71 Eq314 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_74 : ¬ FinImplies Eq71 Eq317 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_75 : ¬ FinImplies Eq71 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_76 : ¬ FinImplies Eq71 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_77 : ¬ FinImplies Eq71 Eq325 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_78 : ¬ FinImplies Eq71 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_79 : ¬ FinImplies Eq71 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_80 : ¬ FinImplies Eq71 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_81 : ¬ FinImplies Eq71 Eq332 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_82 : ¬ FinImplies Eq71 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_83 : ¬ FinImplies Eq71 Eq335 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_84 : FinImplies Eq71 Eq358 := ((atomic_71_54.toFin.trans atomic_54_46.toFin).trans atomic_46_358.toFin)
theorem q_30_85 : ¬ FinImplies Eq71 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_86 : ¬ FinImplies Eq71 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_87 : ¬ FinImplies Eq71 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_88 : ¬ FinImplies Eq71 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_89 : ¬ FinImplies Eq71 Eq363 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_90 : ¬ FinImplies Eq71 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_91 : ¬ FinImplies Eq71 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_92 : ¬ FinImplies Eq71 Eq366 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_93 : ¬ FinImplies Eq71 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_94 : ¬ FinImplies Eq71 Eq369 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_95 : ¬ FinImplies Eq71 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_30_96 : ¬ FinImplies Eq71 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_97 : FinImplies Eq71 Eq374 := (atomic_71_54.toFin.trans atomic_54_374.toFin)
theorem q_30_98 : ¬ FinImplies Eq71 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_99 : ¬ FinImplies Eq71 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_100 : ¬ FinImplies Eq71 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_101 : ¬ FinImplies Eq71 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_102 : ¬ FinImplies Eq71 Eq384 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_30_103 : ¬ FinImplies Eq71 Eq394 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq71 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_0 : FinImplies Eq72 Eq0 := (((atomic_72_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_31_1 : ¬ FinImplies Eq72 Eq1 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_2 : FinImplies Eq72 Eq2 := atomic_72_2.toFin
theorem q_31_3 : ¬ FinImplies Eq72 Eq3 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_4 : ¬ FinImplies Eq72 Eq4 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_5 : FinImplies Eq72 Eq7 := (atomic_72_2.toFin.trans atomic_2_7.toFin)
theorem q_31_6 : ¬ FinImplies Eq72 Eq8 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_7 : ¬ FinImplies Eq72 Eq9 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_8 : ¬ FinImplies Eq72 Eq12 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_9 : ¬ FinImplies Eq72 Eq13 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_10 : ¬ FinImplies Eq72 Eq15 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_11 : FinImplies Eq72 Eq22 := (atomic_72_2.toFin.trans atomic_2_22.toFin)
theorem q_31_12 : ¬ FinImplies Eq72 Eq24 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_13 : ¬ FinImplies Eq72 Eq25 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_14 : ¬ FinImplies Eq72 Eq27 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_15 : ¬ FinImplies Eq72 Eq30 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_16 : ¬ FinImplies Eq72 Eq37 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_17 : ¬ FinImplies Eq72 Eq38 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_18 : ¬ FinImplies Eq72 Eq39 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_19 : ¬ FinImplies Eq72 Eq40 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_20 : ¬ FinImplies Eq72 Eq42 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_21 : FinImplies Eq72 Eq46 := (atomic_72_2.toFin.trans atomic_2_46.toFin)
theorem q_31_22 : ¬ FinImplies Eq72 Eq47 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_23 : ¬ FinImplies Eq72 Eq48 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_24 : ¬ FinImplies Eq72 Eq51 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_25 : ¬ FinImplies Eq72 Eq52 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_26 : ¬ FinImplies Eq72 Eq54 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_27 : ¬ FinImplies Eq72 Eq61 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_28 : ¬ FinImplies Eq72 Eq62 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_29 : ¬ FinImplies Eq72 Eq64 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_30 : ¬ FinImplies Eq72 Eq71 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_31 : FinImplies Eq72 Eq72 := fun _ _ _ h => h
theorem q_31_32 : ¬ FinImplies Eq72 Eq74 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_33 : ¬ FinImplies Eq72 Eq100 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_34 : ¬ FinImplies Eq72 Eq101 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_35 : ¬ FinImplies Eq72 Eq103 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_36 : ¬ FinImplies Eq72 Eq116 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_37 : ¬ FinImplies Eq72 Eq117 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_38 : ¬ FinImplies Eq72 Eq123 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_39 : ¬ FinImplies Eq72 Eq137 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_40 : ¬ FinImplies Eq72 Eq158 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_41 : ¬ FinImplies Eq72 Eq160 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_42 : ¬ FinImplies Eq72 Eq161 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_43 : ¬ FinImplies Eq72 Eq165 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_44 : ¬ FinImplies Eq72 Eq166 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_45 : FinImplies Eq72 Eq202 := ((atomic_72_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_31_46 : ¬ FinImplies Eq72 Eq204 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_47 : ¬ FinImplies Eq72 Eq205 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_48 : ¬ FinImplies Eq72 Eq207 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_49 : ¬ FinImplies Eq72 Eq208 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_50 : ¬ FinImplies Eq72 Eq210 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_51 : ¬ FinImplies Eq72 Eq217 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_52 : ¬ FinImplies Eq72 Eq220 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_53 : ¬ FinImplies Eq72 Eq223 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_54 : ¬ FinImplies Eq72 Eq227 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_55 : ¬ FinImplies Eq72 Eq230 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_56 : ¬ FinImplies Eq72 Eq237 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_57 : ¬ FinImplies Eq72 Eq256 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_58 : ¬ FinImplies Eq72 Eq259 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_59 : ¬ FinImplies Eq72 Eq262 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_60 : ¬ FinImplies Eq72 Eq263 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_61 : ¬ FinImplies Eq72 Eq265 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_62 : ¬ FinImplies Eq72 Eq269 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_63 : ¬ FinImplies Eq72 Eq270 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_64 : ¬ FinImplies Eq72 Eq272 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_65 : FinImplies Eq72 Eq306 := ((atomic_72_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_31_66 : ¬ FinImplies Eq72 Eq307 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_67 : ¬ FinImplies Eq72 Eq308 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_68 : ¬ FinImplies Eq72 Eq309 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_69 : ¬ FinImplies Eq72 Eq310 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_70 : ¬ FinImplies Eq72 Eq311 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_71 : ¬ FinImplies Eq72 Eq312 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_72 : ¬ FinImplies Eq72 Eq313 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_73 : ¬ FinImplies Eq72 Eq314 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_74 : ¬ FinImplies Eq72 Eq317 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_75 : ¬ FinImplies Eq72 Eq322 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_76 : ¬ FinImplies Eq72 Eq324 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_77 : FinImplies Eq72 Eq325 := (atomic_72_2.toFin.trans atomic_2_325.toFin)
theorem q_31_78 : ¬ FinImplies Eq72 Eq326 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_79 : ¬ FinImplies Eq72 Eq328 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_80 : ¬ FinImplies Eq72 Eq331 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_81 : ¬ FinImplies Eq72 Eq332 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_82 : ¬ FinImplies Eq72 Eq334 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_83 : ¬ FinImplies Eq72 Eq335 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_84 : FinImplies Eq72 Eq358 := ((atomic_72_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_31_85 : ¬ FinImplies Eq72 Eq359 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_86 : ¬ FinImplies Eq72 Eq360 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_87 : ¬ FinImplies Eq72 Eq361 := by
  intro h; have hb := @h 7 model31Magma model31_isShelf model31_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_88 : ¬ FinImplies Eq72 Eq362 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_89 : ¬ FinImplies Eq72 Eq363 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_90 : ¬ FinImplies Eq72 Eq364 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_91 : ¬ FinImplies Eq72 Eq365 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_92 : ¬ FinImplies Eq72 Eq366 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_93 : ¬ FinImplies Eq72 Eq367 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_94 : ¬ FinImplies Eq72 Eq369 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_95 : ¬ FinImplies Eq72 Eq370 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_96 : ¬ FinImplies Eq72 Eq371 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_31_97 : FinImplies Eq72 Eq374 := (atomic_72_2.toFin.trans atomic_2_374.toFin)
theorem q_31_98 : ¬ FinImplies Eq72 Eq377 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_99 : ¬ FinImplies Eq72 Eq378 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_100 : ¬ FinImplies Eq72 Eq380 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_101 : ¬ FinImplies Eq72 Eq383 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_102 : ¬ FinImplies Eq72 Eq384 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_31_103 : ¬ FinImplies Eq72 Eq394 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq72 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_0 : FinImplies Eq74 Eq0 := ((atomic_74_46.toFin.trans atomic_46_358.toFin).trans atomic_358_0.toFin)
theorem q_32_1 : ¬ FinImplies Eq74 Eq1 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_2 : ¬ FinImplies Eq74 Eq2 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_3 : ¬ FinImplies Eq74 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_4 : ¬ FinImplies Eq74 Eq4 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_5 : ¬ FinImplies Eq74 Eq7 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_6 : ¬ FinImplies Eq74 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_7 : ¬ FinImplies Eq74 Eq9 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_8 : ¬ FinImplies Eq74 Eq12 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_9 : ¬ FinImplies Eq74 Eq13 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_10 : ¬ FinImplies Eq74 Eq15 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_11 : ¬ FinImplies Eq74 Eq22 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_12 : ¬ FinImplies Eq74 Eq24 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_13 : ¬ FinImplies Eq74 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_14 : ¬ FinImplies Eq74 Eq27 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_15 : ¬ FinImplies Eq74 Eq30 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_16 : ¬ FinImplies Eq74 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_17 : ¬ FinImplies Eq74 Eq38 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_18 : ¬ FinImplies Eq74 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_19 : ¬ FinImplies Eq74 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_20 : ¬ FinImplies Eq74 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_21 : FinImplies Eq74 Eq46 := atomic_74_46.toFin
theorem q_32_22 : ¬ FinImplies Eq74 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_23 : ¬ FinImplies Eq74 Eq48 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_24 : ¬ FinImplies Eq74 Eq51 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_25 : ¬ FinImplies Eq74 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_26 : ¬ FinImplies Eq74 Eq54 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_27 : ¬ FinImplies Eq74 Eq61 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_28 : ¬ FinImplies Eq74 Eq62 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_29 : ¬ FinImplies Eq74 Eq64 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_30 : ¬ FinImplies Eq74 Eq71 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_31 : ¬ FinImplies Eq74 Eq72 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_32 : FinImplies Eq74 Eq74 := fun _ _ _ h => h
theorem q_32_33 : ¬ FinImplies Eq74 Eq100 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_34 : ¬ FinImplies Eq74 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_35 : ¬ FinImplies Eq74 Eq103 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_36 : ¬ FinImplies Eq74 Eq116 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_37 : ¬ FinImplies Eq74 Eq117 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_38 : ¬ FinImplies Eq74 Eq123 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_39 : ¬ FinImplies Eq74 Eq137 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_40 : ¬ FinImplies Eq74 Eq158 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_41 : ¬ FinImplies Eq74 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_42 : ¬ FinImplies Eq74 Eq161 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_43 : ¬ FinImplies Eq74 Eq165 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_44 : ¬ FinImplies Eq74 Eq166 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_45 : ¬ FinImplies Eq74 Eq202 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_46 : ¬ FinImplies Eq74 Eq204 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_47 : ¬ FinImplies Eq74 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_48 : ¬ FinImplies Eq74 Eq207 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_49 : ¬ FinImplies Eq74 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_50 : ¬ FinImplies Eq74 Eq210 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_51 : ¬ FinImplies Eq74 Eq217 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_52 : ¬ FinImplies Eq74 Eq220 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_53 : ¬ FinImplies Eq74 Eq223 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_54 : ¬ FinImplies Eq74 Eq227 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_55 : ¬ FinImplies Eq74 Eq230 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_56 : ¬ FinImplies Eq74 Eq237 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_57 : ¬ FinImplies Eq74 Eq256 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_58 : ¬ FinImplies Eq74 Eq259 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_59 : ¬ FinImplies Eq74 Eq262 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_60 : ¬ FinImplies Eq74 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_61 : ¬ FinImplies Eq74 Eq265 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_62 : ¬ FinImplies Eq74 Eq269 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_63 : ¬ FinImplies Eq74 Eq270 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_64 : ¬ FinImplies Eq74 Eq272 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_65 : ¬ FinImplies Eq74 Eq306 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_66 : ¬ FinImplies Eq74 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_67 : ¬ FinImplies Eq74 Eq308 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_68 : ¬ FinImplies Eq74 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_69 : ¬ FinImplies Eq74 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_70 : ¬ FinImplies Eq74 Eq311 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_71 : ¬ FinImplies Eq74 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_72 : ¬ FinImplies Eq74 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_73 : ¬ FinImplies Eq74 Eq314 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_74 : ¬ FinImplies Eq74 Eq317 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_75 : ¬ FinImplies Eq74 Eq322 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_76 : ¬ FinImplies Eq74 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_77 : ¬ FinImplies Eq74 Eq325 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_78 : ¬ FinImplies Eq74 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_79 : ¬ FinImplies Eq74 Eq328 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_80 : ¬ FinImplies Eq74 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_81 : ¬ FinImplies Eq74 Eq332 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_82 : ¬ FinImplies Eq74 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_83 : ¬ FinImplies Eq74 Eq335 := by
  intro h; have hb := @h 3 model8Magma model8_isShelf model8_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_84 : FinImplies Eq74 Eq358 := (atomic_74_46.toFin.trans atomic_46_358.toFin)
theorem q_32_85 : ¬ FinImplies Eq74 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_86 : ¬ FinImplies Eq74 Eq360 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_87 : ¬ FinImplies Eq74 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_88 : ¬ FinImplies Eq74 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_89 : ¬ FinImplies Eq74 Eq363 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_90 : ¬ FinImplies Eq74 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_91 : ¬ FinImplies Eq74 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_92 : ¬ FinImplies Eq74 Eq366 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_93 : ¬ FinImplies Eq74 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_94 : ¬ FinImplies Eq74 Eq369 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_95 : ¬ FinImplies Eq74 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_32_96 : ¬ FinImplies Eq74 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_97 : FinImplies Eq74 Eq374 := atomic_74_374.toFin
theorem q_32_98 : ¬ FinImplies Eq74 Eq377 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_99 : ¬ FinImplies Eq74 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_100 : ¬ FinImplies Eq74 Eq380 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_101 : ¬ FinImplies Eq74 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_102 : ¬ FinImplies Eq74 Eq384 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_32_103 : ¬ FinImplies Eq74 Eq394 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq74 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_0 : FinImplies Eq100 Eq0 := ((atomic_100_7.toFin.trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_33_1 : ¬ FinImplies Eq100 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_2 : ¬ FinImplies Eq100 Eq2 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_3 : ¬ FinImplies Eq100 Eq3 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_4 : ¬ FinImplies Eq100 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_5 : FinImplies Eq100 Eq7 := atomic_100_7.toFin
theorem q_33_6 : ¬ FinImplies Eq100 Eq8 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_7 : ¬ FinImplies Eq100 Eq9 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq100 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_33_8 : ¬ FinImplies Eq100 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_9 : ¬ FinImplies Eq100 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_10 : ¬ FinImplies Eq100 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_11 : ¬ FinImplies Eq100 Eq22 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_12 : ¬ FinImplies Eq100 Eq24 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_13 : ¬ FinImplies Eq100 Eq25 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_14 : ¬ FinImplies Eq100 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_15 : ¬ FinImplies Eq100 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_16 : ¬ FinImplies Eq100 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_17 : ¬ FinImplies Eq100 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_18 : ¬ FinImplies Eq100 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_19 : ¬ FinImplies Eq100 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_20 : ¬ FinImplies Eq100 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_21 : ¬ FinImplies Eq100 Eq46 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_22 : ¬ FinImplies Eq100 Eq47 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_23 : ¬ FinImplies Eq100 Eq48 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_24 : ¬ FinImplies Eq100 Eq51 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_25 : ¬ FinImplies Eq100 Eq52 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_26 : ¬ FinImplies Eq100 Eq54 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_27 : ¬ FinImplies Eq100 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_28 : ¬ FinImplies Eq100 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_29 : ¬ FinImplies Eq100 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_30 : ¬ FinImplies Eq100 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_31 : ¬ FinImplies Eq100 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_32 : ¬ FinImplies Eq100 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_33 : FinImplies Eq100 Eq100 := fun _ _ _ h => h
theorem q_33_34 : ¬ FinImplies Eq100 Eq101 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_35 : ¬ FinImplies Eq100 Eq103 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq100 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_33_36 : ¬ FinImplies Eq100 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_37 : ¬ FinImplies Eq100 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_38 : ¬ FinImplies Eq100 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_39 : ¬ FinImplies Eq100 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_40 : ¬ FinImplies Eq100 Eq158 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq100 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_33_41 : ¬ FinImplies Eq100 Eq160 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_42 : ¬ FinImplies Eq100 Eq161 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq100 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_33_43 : ¬ FinImplies Eq100 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_44 : ¬ FinImplies Eq100 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_45 : ¬ FinImplies Eq100 Eq202 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_46 : ¬ FinImplies Eq100 Eq204 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_47 : ¬ FinImplies Eq100 Eq205 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_48 : ¬ FinImplies Eq100 Eq207 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_49 : ¬ FinImplies Eq100 Eq208 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_50 : ¬ FinImplies Eq100 Eq210 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_51 : ¬ FinImplies Eq100 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_52 : ¬ FinImplies Eq100 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_53 : ¬ FinImplies Eq100 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_54 : ¬ FinImplies Eq100 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_55 : ¬ FinImplies Eq100 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_56 : ¬ FinImplies Eq100 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_57 : ¬ FinImplies Eq100 Eq256 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_58 : ¬ FinImplies Eq100 Eq259 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_59 : ¬ FinImplies Eq100 Eq262 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_60 : ¬ FinImplies Eq100 Eq263 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_61 : ¬ FinImplies Eq100 Eq265 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_62 : ¬ FinImplies Eq100 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_63 : ¬ FinImplies Eq100 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_64 : ¬ FinImplies Eq100 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_65 : ¬ FinImplies Eq100 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_66 : ¬ FinImplies Eq100 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_67 : ¬ FinImplies Eq100 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_68 : ¬ FinImplies Eq100 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_69 : ¬ FinImplies Eq100 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_70 : ¬ FinImplies Eq100 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_71 : ¬ FinImplies Eq100 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_72 : ¬ FinImplies Eq100 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_73 : ¬ FinImplies Eq100 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_74 : ¬ FinImplies Eq100 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_75 : ¬ FinImplies Eq100 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_76 : ¬ FinImplies Eq100 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_77 : ¬ FinImplies Eq100 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_78 : ¬ FinImplies Eq100 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_79 : ¬ FinImplies Eq100 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_80 : ¬ FinImplies Eq100 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_81 : ¬ FinImplies Eq100 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_82 : ¬ FinImplies Eq100 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_83 : ¬ FinImplies Eq100 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_84 : FinImplies Eq100 Eq358 := (atomic_100_7.toFin.trans atomic_7_358.toFin)
theorem q_33_85 : ¬ FinImplies Eq100 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_86 : ¬ FinImplies Eq100 Eq360 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq100 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_33_87 : ¬ FinImplies Eq100 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_88 : ¬ FinImplies Eq100 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_89 : ¬ FinImplies Eq100 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_90 : ¬ FinImplies Eq100 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_91 : ¬ FinImplies Eq100 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_92 : ¬ FinImplies Eq100 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_93 : ¬ FinImplies Eq100 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_94 : ¬ FinImplies Eq100 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_95 : ¬ FinImplies Eq100 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_96 : ¬ FinImplies Eq100 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_97 : ¬ FinImplies Eq100 Eq374 := by
  intro h; have hb := @h 6 model29Magma model29_isShelf model29_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_98 : ¬ FinImplies Eq100 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq100 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_33_99 : ¬ FinImplies Eq100 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_100 : ¬ FinImplies Eq100 Eq380 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq100 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_33_101 : ¬ FinImplies Eq100 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_102 : ¬ FinImplies Eq100 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_33_103 : ¬ FinImplies Eq100 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq100 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_0 : FinImplies Eq101 Eq0 := (((atomic_101_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin).trans atomic_358_0.toFin)
theorem q_34_1 : ¬ FinImplies Eq101 Eq1 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_2 : FinImplies Eq101 Eq2 := atomic_101_2.toFin
theorem q_34_3 : ¬ FinImplies Eq101 Eq3 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_4 : ¬ FinImplies Eq101 Eq4 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_5 : FinImplies Eq101 Eq7 := (atomic_101_2.toFin.trans atomic_2_7.toFin)
theorem q_34_6 : ¬ FinImplies Eq101 Eq8 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_7 : ¬ FinImplies Eq101 Eq9 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_8 : ¬ FinImplies Eq101 Eq12 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_9 : ¬ FinImplies Eq101 Eq13 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_10 : ¬ FinImplies Eq101 Eq15 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_11 : FinImplies Eq101 Eq22 := (atomic_101_2.toFin.trans atomic_2_22.toFin)
theorem q_34_12 : ¬ FinImplies Eq101 Eq24 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_13 : ¬ FinImplies Eq101 Eq25 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq101 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_34_14 : ¬ FinImplies Eq101 Eq27 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_15 : ¬ FinImplies Eq101 Eq30 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_16 : ¬ FinImplies Eq101 Eq37 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_17 : ¬ FinImplies Eq101 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_18 : ¬ FinImplies Eq101 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_19 : ¬ FinImplies Eq101 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_20 : ¬ FinImplies Eq101 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_21 : FinImplies Eq101 Eq46 := (atomic_101_2.toFin.trans atomic_2_46.toFin)
theorem q_34_22 : ¬ FinImplies Eq101 Eq47 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_23 : ¬ FinImplies Eq101 Eq48 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_24 : ¬ FinImplies Eq101 Eq51 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_25 : ¬ FinImplies Eq101 Eq52 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq101 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_34_26 : ¬ FinImplies Eq101 Eq54 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq101 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_34_27 : ¬ FinImplies Eq101 Eq61 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_28 : ¬ FinImplies Eq101 Eq62 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_29 : ¬ FinImplies Eq101 Eq64 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_30 : ¬ FinImplies Eq101 Eq71 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_31 : ¬ FinImplies Eq101 Eq72 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_32 : ¬ FinImplies Eq101 Eq74 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_33 : ¬ FinImplies Eq101 Eq100 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_34 : FinImplies Eq101 Eq101 := fun _ _ _ h => h
theorem q_34_35 : ¬ FinImplies Eq101 Eq103 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_36 : ¬ FinImplies Eq101 Eq116 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_37 : ¬ FinImplies Eq101 Eq117 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_38 : ¬ FinImplies Eq101 Eq123 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_39 : ¬ FinImplies Eq101 Eq137 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_40 : ¬ FinImplies Eq101 Eq158 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_41 : ¬ FinImplies Eq101 Eq160 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_42 : ¬ FinImplies Eq101 Eq161 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_43 : ¬ FinImplies Eq101 Eq165 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_44 : ¬ FinImplies Eq101 Eq166 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_45 : FinImplies Eq101 Eq202 := ((atomic_101_2.toFin.trans atomic_2_22.toFin).trans atomic_22_202.toFin)
theorem q_34_46 : ¬ FinImplies Eq101 Eq204 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_47 : ¬ FinImplies Eq101 Eq205 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_48 : ¬ FinImplies Eq101 Eq207 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_49 : ¬ FinImplies Eq101 Eq208 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_50 : ¬ FinImplies Eq101 Eq210 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_51 : ¬ FinImplies Eq101 Eq217 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_52 : ¬ FinImplies Eq101 Eq220 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_53 : ¬ FinImplies Eq101 Eq223 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_54 : ¬ FinImplies Eq101 Eq227 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_55 : ¬ FinImplies Eq101 Eq230 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_56 : ¬ FinImplies Eq101 Eq237 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_57 : ¬ FinImplies Eq101 Eq256 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_58 : ¬ FinImplies Eq101 Eq259 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_59 : ¬ FinImplies Eq101 Eq262 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq101 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_34_60 : ¬ FinImplies Eq101 Eq263 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_61 : ¬ FinImplies Eq101 Eq265 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_62 : ¬ FinImplies Eq101 Eq269 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_63 : ¬ FinImplies Eq101 Eq270 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_64 : ¬ FinImplies Eq101 Eq272 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_65 : FinImplies Eq101 Eq306 := ((atomic_101_2.toFin.trans atomic_2_22.toFin).trans atomic_22_306.toFin)
theorem q_34_66 : ¬ FinImplies Eq101 Eq307 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_67 : ¬ FinImplies Eq101 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_68 : ¬ FinImplies Eq101 Eq309 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_69 : ¬ FinImplies Eq101 Eq310 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_70 : ¬ FinImplies Eq101 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_71 : ¬ FinImplies Eq101 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_72 : ¬ FinImplies Eq101 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_73 : ¬ FinImplies Eq101 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_74 : ¬ FinImplies Eq101 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_75 : ¬ FinImplies Eq101 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_76 : ¬ FinImplies Eq101 Eq324 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_77 : FinImplies Eq101 Eq325 := (atomic_101_2.toFin.trans atomic_2_325.toFin)
theorem q_34_78 : ¬ FinImplies Eq101 Eq326 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_79 : ¬ FinImplies Eq101 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_80 : ¬ FinImplies Eq101 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_81 : ¬ FinImplies Eq101 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_82 : ¬ FinImplies Eq101 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_83 : ¬ FinImplies Eq101 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_84 : FinImplies Eq101 Eq358 := ((atomic_101_2.toFin.trans atomic_2_7.toFin).trans atomic_7_358.toFin)
theorem q_34_85 : ¬ FinImplies Eq101 Eq359 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_86 : ¬ FinImplies Eq101 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_87 : ¬ FinImplies Eq101 Eq361 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq101 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_34_88 : ¬ FinImplies Eq101 Eq362 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_89 : ¬ FinImplies Eq101 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_90 : ¬ FinImplies Eq101 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_91 : ¬ FinImplies Eq101 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_92 : ¬ FinImplies Eq101 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_93 : ¬ FinImplies Eq101 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_94 : ¬ FinImplies Eq101 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_95 : ¬ FinImplies Eq101 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_96 : ¬ FinImplies Eq101 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_34_97 : FinImplies Eq101 Eq374 := (atomic_101_2.toFin.trans atomic_2_374.toFin)
theorem q_34_98 : ¬ FinImplies Eq101 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_99 : ¬ FinImplies Eq101 Eq378 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_100 : ¬ FinImplies Eq101 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_101 : ¬ FinImplies Eq101 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_102 : ¬ FinImplies Eq101 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_34_103 : ¬ FinImplies Eq101 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq101 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_28 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_29 (cj : Fin 104) : Bool :=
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
              true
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

def qRowBool_30 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_31 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_32 (cj : Fin 104) : Bool :=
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

def qRowBool_33 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_34 (cj : Fin 104) : Bool :=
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

end

end SelfDistributive.QuotientMatrix
