module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 12 (classes 80..85, 624 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_80_0 : FinImplies Eq331 Eq0 := (atomic_331_42.toFin.trans atomic_42_0.toFin)
theorem q_80_1 : ¬ FinImplies Eq331 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_2 : ¬ FinImplies Eq331 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_3 : ¬ FinImplies Eq331 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_4 : ¬ FinImplies Eq331 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_5 : ¬ FinImplies Eq331 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_6 : ¬ FinImplies Eq331 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_7 : ¬ FinImplies Eq331 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_8 : ¬ FinImplies Eq331 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_9 : ¬ FinImplies Eq331 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_10 : ¬ FinImplies Eq331 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_11 : ¬ FinImplies Eq331 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_12 : ¬ FinImplies Eq331 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_13 : ¬ FinImplies Eq331 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_14 : ¬ FinImplies Eq331 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_15 : ¬ FinImplies Eq331 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_16 : ¬ FinImplies Eq331 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_17 : ¬ FinImplies Eq331 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_18 : ¬ FinImplies Eq331 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_19 : ¬ FinImplies Eq331 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_20 : FinImplies Eq331 Eq42 := atomic_331_42.toFin
theorem q_80_21 : ¬ FinImplies Eq331 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_22 : ¬ FinImplies Eq331 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_23 : ¬ FinImplies Eq331 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_24 : ¬ FinImplies Eq331 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_25 : ¬ FinImplies Eq331 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_26 : ¬ FinImplies Eq331 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_27 : ¬ FinImplies Eq331 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_28 : ¬ FinImplies Eq331 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_29 : ¬ FinImplies Eq331 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_30 : ¬ FinImplies Eq331 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_31 : ¬ FinImplies Eq331 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_32 : ¬ FinImplies Eq331 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_33 : ¬ FinImplies Eq331 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_34 : ¬ FinImplies Eq331 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_35 : ¬ FinImplies Eq331 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_36 : ¬ FinImplies Eq331 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_37 : ¬ FinImplies Eq331 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_38 : ¬ FinImplies Eq331 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_39 : ¬ FinImplies Eq331 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_40 : ¬ FinImplies Eq331 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_41 : ¬ FinImplies Eq331 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_42 : ¬ FinImplies Eq331 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_43 : ¬ FinImplies Eq331 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_44 : ¬ FinImplies Eq331 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_45 : ¬ FinImplies Eq331 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_46 : ¬ FinImplies Eq331 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_47 : ¬ FinImplies Eq331 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_48 : ¬ FinImplies Eq331 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_49 : ¬ FinImplies Eq331 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_50 : ¬ FinImplies Eq331 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_51 : ¬ FinImplies Eq331 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_52 : ¬ FinImplies Eq331 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_53 : ¬ FinImplies Eq331 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_54 : ¬ FinImplies Eq331 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_55 : ¬ FinImplies Eq331 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_56 : ¬ FinImplies Eq331 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_57 : ¬ FinImplies Eq331 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_58 : ¬ FinImplies Eq331 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_59 : ¬ FinImplies Eq331 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_60 : ¬ FinImplies Eq331 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_61 : ¬ FinImplies Eq331 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_62 : ¬ FinImplies Eq331 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_63 : ¬ FinImplies Eq331 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_64 : ¬ FinImplies Eq331 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_65 : FinImplies Eq331 Eq306 := (atomic_331_325.toFin.trans atomic_325_306.toFin)
theorem q_80_66 : ¬ FinImplies Eq331 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_67 : ¬ FinImplies Eq331 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_68 : ¬ FinImplies Eq331 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_69 : ¬ FinImplies Eq331 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_70 : ¬ FinImplies Eq331 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_71 : ¬ FinImplies Eq331 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_72 : ¬ FinImplies Eq331 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_73 : ¬ FinImplies Eq331 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_74 : ¬ FinImplies Eq331 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_75 : ¬ FinImplies Eq331 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_76 : ¬ FinImplies Eq331 Eq324 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_77 : FinImplies Eq331 Eq325 := atomic_331_325.toFin
theorem q_80_78 : ¬ FinImplies Eq331 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_79 : ¬ FinImplies Eq331 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_80 : FinImplies Eq331 Eq331 := fun _ _ _ h => h
theorem q_80_81 : ¬ FinImplies Eq331 Eq332 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_82 : ¬ FinImplies Eq331 Eq334 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_83 : ¬ FinImplies Eq331 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_84 : FinImplies Eq331 Eq358 := (atomic_331_325.toFin.trans atomic_325_358.toFin)
theorem q_80_85 : ¬ FinImplies Eq331 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_86 : ¬ FinImplies Eq331 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_87 : ¬ FinImplies Eq331 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_88 : ¬ FinImplies Eq331 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_89 : ¬ FinImplies Eq331 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_90 : ¬ FinImplies Eq331 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_91 : ¬ FinImplies Eq331 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_92 : ¬ FinImplies Eq331 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_93 : ¬ FinImplies Eq331 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_94 : ¬ FinImplies Eq331 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_95 : ¬ FinImplies Eq331 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_96 : ¬ FinImplies Eq331 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_97 : FinImplies Eq331 Eq374 := atomic_331_374.toFin
theorem q_80_98 : ¬ FinImplies Eq331 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_99 : ¬ FinImplies Eq331 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_100 : ¬ FinImplies Eq331 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_80_101 : ¬ FinImplies Eq331 Eq383 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_102 : ¬ FinImplies Eq331 Eq384 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq331 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_80_103 : ¬ FinImplies Eq331 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq331 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_0 : FinImplies Eq332 Eq0 := ((atomic_332_325.toFin.trans atomic_325_306.toFin).trans atomic_306_0.toFin)
theorem q_81_1 : ¬ FinImplies Eq332 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_2 : ¬ FinImplies Eq332 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_3 : ¬ FinImplies Eq332 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_4 : ¬ FinImplies Eq332 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_5 : ¬ FinImplies Eq332 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_6 : ¬ FinImplies Eq332 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_7 : ¬ FinImplies Eq332 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_8 : ¬ FinImplies Eq332 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_9 : ¬ FinImplies Eq332 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_10 : ¬ FinImplies Eq332 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_11 : ¬ FinImplies Eq332 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_12 : ¬ FinImplies Eq332 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_13 : ¬ FinImplies Eq332 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_14 : ¬ FinImplies Eq332 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_15 : ¬ FinImplies Eq332 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_16 : ¬ FinImplies Eq332 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_17 : ¬ FinImplies Eq332 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_18 : ¬ FinImplies Eq332 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_19 : ¬ FinImplies Eq332 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_20 : ¬ FinImplies Eq332 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_21 : ¬ FinImplies Eq332 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_22 : ¬ FinImplies Eq332 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_23 : ¬ FinImplies Eq332 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_24 : ¬ FinImplies Eq332 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_25 : ¬ FinImplies Eq332 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_26 : ¬ FinImplies Eq332 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_27 : ¬ FinImplies Eq332 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_28 : ¬ FinImplies Eq332 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_29 : ¬ FinImplies Eq332 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_30 : ¬ FinImplies Eq332 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_31 : ¬ FinImplies Eq332 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_32 : ¬ FinImplies Eq332 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_33 : ¬ FinImplies Eq332 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_34 : ¬ FinImplies Eq332 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_35 : ¬ FinImplies Eq332 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_36 : ¬ FinImplies Eq332 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_37 : ¬ FinImplies Eq332 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_38 : ¬ FinImplies Eq332 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_39 : ¬ FinImplies Eq332 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_40 : ¬ FinImplies Eq332 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_41 : ¬ FinImplies Eq332 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_42 : ¬ FinImplies Eq332 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_43 : ¬ FinImplies Eq332 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_44 : ¬ FinImplies Eq332 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_45 : ¬ FinImplies Eq332 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_46 : ¬ FinImplies Eq332 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_47 : ¬ FinImplies Eq332 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_48 : ¬ FinImplies Eq332 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_49 : ¬ FinImplies Eq332 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_50 : ¬ FinImplies Eq332 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_51 : ¬ FinImplies Eq332 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_52 : ¬ FinImplies Eq332 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_53 : ¬ FinImplies Eq332 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_54 : ¬ FinImplies Eq332 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_55 : ¬ FinImplies Eq332 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_56 : ¬ FinImplies Eq332 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_57 : ¬ FinImplies Eq332 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_58 : ¬ FinImplies Eq332 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_59 : ¬ FinImplies Eq332 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_60 : ¬ FinImplies Eq332 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_61 : ¬ FinImplies Eq332 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_62 : ¬ FinImplies Eq332 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_63 : ¬ FinImplies Eq332 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_64 : ¬ FinImplies Eq332 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_65 : FinImplies Eq332 Eq306 := (atomic_332_325.toFin.trans atomic_325_306.toFin)
theorem q_81_66 : ¬ FinImplies Eq332 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_67 : ¬ FinImplies Eq332 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_68 : ¬ FinImplies Eq332 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_69 : ¬ FinImplies Eq332 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_70 : ¬ FinImplies Eq332 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_71 : ¬ FinImplies Eq332 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_72 : ¬ FinImplies Eq332 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_73 : ¬ FinImplies Eq332 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_74 : ¬ FinImplies Eq332 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_75 : ¬ FinImplies Eq332 Eq322 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq332 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_76 : ¬ FinImplies Eq332 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_77 : FinImplies Eq332 Eq325 := atomic_332_325.toFin
theorem q_81_78 : ¬ FinImplies Eq332 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_79 : ¬ FinImplies Eq332 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_80 : ¬ FinImplies Eq332 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_81 : FinImplies Eq332 Eq332 := fun _ _ _ h => h
theorem q_81_82 : ¬ FinImplies Eq332 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_83 : ¬ FinImplies Eq332 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_84 : FinImplies Eq332 Eq358 := (atomic_332_325.toFin.trans atomic_325_358.toFin)
theorem q_81_85 : ¬ FinImplies Eq332 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_86 : ¬ FinImplies Eq332 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_87 : ¬ FinImplies Eq332 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_88 : ¬ FinImplies Eq332 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_89 : ¬ FinImplies Eq332 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_90 : ¬ FinImplies Eq332 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_91 : ¬ FinImplies Eq332 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_92 : ¬ FinImplies Eq332 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_93 : ¬ FinImplies Eq332 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_94 : ¬ FinImplies Eq332 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_95 : ¬ FinImplies Eq332 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_96 : ¬ FinImplies Eq332 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_97 : FinImplies Eq332 Eq374 := atomic_332_374.toFin
theorem q_81_98 : ¬ FinImplies Eq332 Eq377 := by
  intro h; have hb := @h 3 model15Magma model15_isShelf model15_sat_Eq332 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_99 : ¬ FinImplies Eq332 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_100 : ¬ FinImplies Eq332 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_81_101 : ¬ FinImplies Eq332 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq332 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_81_102 : FinImplies Eq332 Eq384 := atomic_332_384.toFin
theorem q_81_103 : ¬ FinImplies Eq332 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq332 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_0 : FinImplies Eq334 Eq0 := ((atomic_334_325.toFin.trans atomic_325_306.toFin).trans atomic_306_0.toFin)
theorem q_82_1 : ¬ FinImplies Eq334 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_2 : ¬ FinImplies Eq334 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_3 : ¬ FinImplies Eq334 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_4 : ¬ FinImplies Eq334 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_5 : ¬ FinImplies Eq334 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_6 : ¬ FinImplies Eq334 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_7 : ¬ FinImplies Eq334 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_8 : ¬ FinImplies Eq334 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_9 : ¬ FinImplies Eq334 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_10 : ¬ FinImplies Eq334 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_11 : ¬ FinImplies Eq334 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_12 : ¬ FinImplies Eq334 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_13 : ¬ FinImplies Eq334 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_14 : ¬ FinImplies Eq334 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_15 : ¬ FinImplies Eq334 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_16 : ¬ FinImplies Eq334 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_17 : ¬ FinImplies Eq334 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_18 : ¬ FinImplies Eq334 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_19 : ¬ FinImplies Eq334 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_20 : ¬ FinImplies Eq334 Eq42 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_21 : ¬ FinImplies Eq334 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_22 : ¬ FinImplies Eq334 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_23 : ¬ FinImplies Eq334 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_24 : ¬ FinImplies Eq334 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_25 : ¬ FinImplies Eq334 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_26 : ¬ FinImplies Eq334 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_27 : ¬ FinImplies Eq334 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_28 : ¬ FinImplies Eq334 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_29 : ¬ FinImplies Eq334 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_30 : ¬ FinImplies Eq334 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_31 : ¬ FinImplies Eq334 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_32 : ¬ FinImplies Eq334 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_33 : ¬ FinImplies Eq334 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_34 : ¬ FinImplies Eq334 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_35 : ¬ FinImplies Eq334 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_36 : ¬ FinImplies Eq334 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_37 : ¬ FinImplies Eq334 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_38 : ¬ FinImplies Eq334 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_39 : ¬ FinImplies Eq334 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_40 : ¬ FinImplies Eq334 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_41 : ¬ FinImplies Eq334 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_42 : ¬ FinImplies Eq334 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_43 : ¬ FinImplies Eq334 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_44 : ¬ FinImplies Eq334 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_45 : ¬ FinImplies Eq334 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_46 : ¬ FinImplies Eq334 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_47 : ¬ FinImplies Eq334 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_48 : ¬ FinImplies Eq334 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_49 : ¬ FinImplies Eq334 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_50 : ¬ FinImplies Eq334 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_51 : ¬ FinImplies Eq334 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_52 : ¬ FinImplies Eq334 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_53 : ¬ FinImplies Eq334 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_54 : ¬ FinImplies Eq334 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_55 : ¬ FinImplies Eq334 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_56 : ¬ FinImplies Eq334 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_57 : ¬ FinImplies Eq334 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_58 : ¬ FinImplies Eq334 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_59 : ¬ FinImplies Eq334 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_60 : ¬ FinImplies Eq334 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_61 : ¬ FinImplies Eq334 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_62 : ¬ FinImplies Eq334 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_63 : ¬ FinImplies Eq334 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_64 : ¬ FinImplies Eq334 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_65 : FinImplies Eq334 Eq306 := (atomic_334_325.toFin.trans atomic_325_306.toFin)
theorem q_82_66 : ¬ FinImplies Eq334 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_67 : ¬ FinImplies Eq334 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_68 : ¬ FinImplies Eq334 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_69 : ¬ FinImplies Eq334 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_70 : ¬ FinImplies Eq334 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_71 : ¬ FinImplies Eq334 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_72 : ¬ FinImplies Eq334 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_73 : ¬ FinImplies Eq334 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_74 : ¬ FinImplies Eq334 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_75 : ¬ FinImplies Eq334 Eq322 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_76 : ¬ FinImplies Eq334 Eq324 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_77 : FinImplies Eq334 Eq325 := atomic_334_325.toFin
theorem q_82_78 : ¬ FinImplies Eq334 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_79 : ¬ FinImplies Eq334 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_80 : ¬ FinImplies Eq334 Eq331 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_81 : ¬ FinImplies Eq334 Eq332 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_82 : FinImplies Eq334 Eq334 := fun _ _ _ h => h
theorem q_82_83 : ¬ FinImplies Eq334 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_84 : FinImplies Eq334 Eq358 := (atomic_334_325.toFin.trans atomic_325_358.toFin)
theorem q_82_85 : ¬ FinImplies Eq334 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_86 : ¬ FinImplies Eq334 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_87 : ¬ FinImplies Eq334 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_88 : ¬ FinImplies Eq334 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_89 : ¬ FinImplies Eq334 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_90 : ¬ FinImplies Eq334 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_91 : ¬ FinImplies Eq334 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_92 : ¬ FinImplies Eq334 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_93 : ¬ FinImplies Eq334 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_94 : ¬ FinImplies Eq334 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_95 : ¬ FinImplies Eq334 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_96 : ¬ FinImplies Eq334 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_97 : FinImplies Eq334 Eq374 := atomic_334_374.toFin
theorem q_82_98 : ¬ FinImplies Eq334 Eq377 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_99 : ¬ FinImplies Eq334 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_100 : ¬ FinImplies Eq334 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_82_101 : ¬ FinImplies Eq334 Eq383 := by
  intro h; have hb := @h 5 model22Magma model22_isShelf model22_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_102 : ¬ FinImplies Eq334 Eq384 := by
  intro h; have hb := @h 4 model21Magma model21_isShelf model21_sat_Eq334 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_82_103 : ¬ FinImplies Eq334 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq334 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_0 : FinImplies Eq335 Eq0 := (((atomic_335_317.toFin.trans atomic_317_314.toFin).trans atomic_314_306.toFin).trans atomic_306_0.toFin)
theorem q_83_1 : ¬ FinImplies Eq335 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_2 : ¬ FinImplies Eq335 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_3 : ¬ FinImplies Eq335 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_4 : ¬ FinImplies Eq335 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_5 : ¬ FinImplies Eq335 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_6 : ¬ FinImplies Eq335 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_7 : ¬ FinImplies Eq335 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_8 : ¬ FinImplies Eq335 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_9 : ¬ FinImplies Eq335 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_10 : ¬ FinImplies Eq335 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_11 : ¬ FinImplies Eq335 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_12 : ¬ FinImplies Eq335 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_13 : ¬ FinImplies Eq335 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_14 : ¬ FinImplies Eq335 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_15 : ¬ FinImplies Eq335 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_16 : ¬ FinImplies Eq335 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_17 : FinImplies Eq335 Eq38 := atomic_335_38.toFin
theorem q_83_18 : ¬ FinImplies Eq335 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_19 : ¬ FinImplies Eq335 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_20 : ¬ FinImplies Eq335 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_21 : ¬ FinImplies Eq335 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_22 : ¬ FinImplies Eq335 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_23 : ¬ FinImplies Eq335 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_24 : ¬ FinImplies Eq335 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_25 : ¬ FinImplies Eq335 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_26 : ¬ FinImplies Eq335 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_27 : ¬ FinImplies Eq335 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_28 : ¬ FinImplies Eq335 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_29 : ¬ FinImplies Eq335 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_30 : ¬ FinImplies Eq335 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_31 : ¬ FinImplies Eq335 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_32 : ¬ FinImplies Eq335 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_33 : ¬ FinImplies Eq335 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_34 : ¬ FinImplies Eq335 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_35 : ¬ FinImplies Eq335 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_36 : ¬ FinImplies Eq335 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_37 : ¬ FinImplies Eq335 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_38 : ¬ FinImplies Eq335 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_39 : ¬ FinImplies Eq335 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_40 : ¬ FinImplies Eq335 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_41 : ¬ FinImplies Eq335 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_42 : ¬ FinImplies Eq335 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_43 : ¬ FinImplies Eq335 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_44 : ¬ FinImplies Eq335 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_45 : ¬ FinImplies Eq335 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_46 : ¬ FinImplies Eq335 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_47 : ¬ FinImplies Eq335 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_48 : ¬ FinImplies Eq335 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_49 : ¬ FinImplies Eq335 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_50 : ¬ FinImplies Eq335 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_51 : ¬ FinImplies Eq335 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_52 : ¬ FinImplies Eq335 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_53 : ¬ FinImplies Eq335 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_54 : ¬ FinImplies Eq335 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_55 : ¬ FinImplies Eq335 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_56 : ¬ FinImplies Eq335 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_57 : ¬ FinImplies Eq335 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_58 : ¬ FinImplies Eq335 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_59 : ¬ FinImplies Eq335 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_60 : ¬ FinImplies Eq335 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_61 : ¬ FinImplies Eq335 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_62 : ¬ FinImplies Eq335 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_63 : ¬ FinImplies Eq335 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_64 : ¬ FinImplies Eq335 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq335 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_65 : FinImplies Eq335 Eq306 := ((atomic_335_317.toFin.trans atomic_317_314.toFin).trans atomic_314_306.toFin)
theorem q_83_66 : ¬ FinImplies Eq335 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_67 : FinImplies Eq335 Eq308 := (atomic_335_328.toFin.trans atomic_328_308.toFin)
theorem q_83_68 : ¬ FinImplies Eq335 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_69 : ¬ FinImplies Eq335 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_70 : FinImplies Eq335 Eq311 := (atomic_335_317.toFin.trans atomic_317_311.toFin)
theorem q_83_71 : ¬ FinImplies Eq335 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_72 : ¬ FinImplies Eq335 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_73 : FinImplies Eq335 Eq314 := (atomic_335_317.toFin.trans atomic_317_314.toFin)
theorem q_83_74 : FinImplies Eq335 Eq317 := atomic_335_317.toFin
theorem q_83_75 : FinImplies Eq335 Eq322 := (atomic_335_328.toFin.trans atomic_328_322.toFin)
theorem q_83_76 : ¬ FinImplies Eq335 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_77 : FinImplies Eq335 Eq325 := (atomic_335_328.toFin.trans atomic_328_325.toFin)
theorem q_83_78 : ¬ FinImplies Eq335 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_79 : FinImplies Eq335 Eq328 := atomic_335_328.toFin
theorem q_83_80 : ¬ FinImplies Eq335 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_81 : FinImplies Eq335 Eq332 := atomic_335_332.toFin
theorem q_83_82 : ¬ FinImplies Eq335 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_83 : FinImplies Eq335 Eq335 := fun _ _ _ h => h
theorem q_83_84 : FinImplies Eq335 Eq358 := ((atomic_335_328.toFin.trans atomic_328_325.toFin).trans atomic_325_358.toFin)
theorem q_83_85 : ¬ FinImplies Eq335 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_86 : FinImplies Eq335 Eq360 := ((atomic_335_38.toFin.trans atomic_38_369.toFin).trans atomic_369_360.toFin)
theorem q_83_87 : ¬ FinImplies Eq335 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_88 : ¬ FinImplies Eq335 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_89 : FinImplies Eq335 Eq363 := ((atomic_335_38.toFin.trans atomic_38_369.toFin).trans atomic_369_363.toFin)
theorem q_83_90 : ¬ FinImplies Eq335 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_91 : ¬ FinImplies Eq335 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_92 : FinImplies Eq335 Eq366 := ((atomic_335_38.toFin.trans atomic_38_369.toFin).trans atomic_369_366.toFin)
theorem q_83_93 : ¬ FinImplies Eq335 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_94 : FinImplies Eq335 Eq369 := (atomic_335_38.toFin.trans atomic_38_369.toFin)
theorem q_83_95 : ¬ FinImplies Eq335 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_83_96 : ¬ FinImplies Eq335 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_97 : FinImplies Eq335 Eq374 := (atomic_335_332.toFin.trans atomic_332_374.toFin)
theorem q_83_98 : FinImplies Eq335 Eq377 := ((atomic_335_38.toFin.trans atomic_38_380.toFin).trans atomic_380_377.toFin)
theorem q_83_99 : ¬ FinImplies Eq335 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_100 : FinImplies Eq335 Eq380 := (atomic_335_38.toFin.trans atomic_38_380.toFin)
theorem q_83_101 : ¬ FinImplies Eq335 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq335 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_83_102 : FinImplies Eq335 Eq384 := (atomic_335_332.toFin.trans atomic_332_384.toFin)
theorem q_83_103 : FinImplies Eq335 Eq394 := (atomic_335_38.toFin.trans atomic_38_394.toFin)
theorem q_84_0 : FinImplies Eq358 Eq0 := atomic_358_0.toFin
theorem q_84_1 : ¬ FinImplies Eq358 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_2 : ¬ FinImplies Eq358 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_3 : ¬ FinImplies Eq358 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_4 : ¬ FinImplies Eq358 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_5 : ¬ FinImplies Eq358 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_6 : ¬ FinImplies Eq358 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_7 : ¬ FinImplies Eq358 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_8 : ¬ FinImplies Eq358 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_9 : ¬ FinImplies Eq358 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_10 : ¬ FinImplies Eq358 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_11 : ¬ FinImplies Eq358 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_12 : ¬ FinImplies Eq358 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_13 : ¬ FinImplies Eq358 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_14 : ¬ FinImplies Eq358 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_15 : ¬ FinImplies Eq358 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_16 : ¬ FinImplies Eq358 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_17 : ¬ FinImplies Eq358 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_18 : ¬ FinImplies Eq358 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_19 : ¬ FinImplies Eq358 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_20 : ¬ FinImplies Eq358 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_21 : ¬ FinImplies Eq358 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_22 : ¬ FinImplies Eq358 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_23 : ¬ FinImplies Eq358 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_24 : ¬ FinImplies Eq358 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_25 : ¬ FinImplies Eq358 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_26 : ¬ FinImplies Eq358 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_27 : ¬ FinImplies Eq358 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_28 : ¬ FinImplies Eq358 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_29 : ¬ FinImplies Eq358 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_30 : ¬ FinImplies Eq358 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_31 : ¬ FinImplies Eq358 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_32 : ¬ FinImplies Eq358 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_33 : ¬ FinImplies Eq358 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_34 : ¬ FinImplies Eq358 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_35 : ¬ FinImplies Eq358 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_36 : ¬ FinImplies Eq358 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_37 : ¬ FinImplies Eq358 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_38 : ¬ FinImplies Eq358 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_39 : ¬ FinImplies Eq358 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_40 : ¬ FinImplies Eq358 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_41 : ¬ FinImplies Eq358 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_42 : ¬ FinImplies Eq358 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_43 : ¬ FinImplies Eq358 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_44 : ¬ FinImplies Eq358 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_45 : ¬ FinImplies Eq358 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_46 : ¬ FinImplies Eq358 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_47 : ¬ FinImplies Eq358 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_48 : ¬ FinImplies Eq358 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_49 : ¬ FinImplies Eq358 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_50 : ¬ FinImplies Eq358 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_51 : ¬ FinImplies Eq358 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_52 : ¬ FinImplies Eq358 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_53 : ¬ FinImplies Eq358 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_54 : ¬ FinImplies Eq358 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_55 : ¬ FinImplies Eq358 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_56 : ¬ FinImplies Eq358 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_57 : ¬ FinImplies Eq358 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_58 : ¬ FinImplies Eq358 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_59 : ¬ FinImplies Eq358 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_60 : ¬ FinImplies Eq358 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_61 : ¬ FinImplies Eq358 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_62 : ¬ FinImplies Eq358 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_63 : ¬ FinImplies Eq358 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_64 : ¬ FinImplies Eq358 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_65 : ¬ FinImplies Eq358 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq358 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_66 : ¬ FinImplies Eq358 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_67 : ¬ FinImplies Eq358 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_68 : ¬ FinImplies Eq358 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_69 : ¬ FinImplies Eq358 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_70 : ¬ FinImplies Eq358 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_71 : ¬ FinImplies Eq358 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_72 : ¬ FinImplies Eq358 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_73 : ¬ FinImplies Eq358 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_74 : ¬ FinImplies Eq358 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_75 : ¬ FinImplies Eq358 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq358 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_76 : ¬ FinImplies Eq358 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_77 : ¬ FinImplies Eq358 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq358 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_78 : ¬ FinImplies Eq358 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_79 : ¬ FinImplies Eq358 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_80 : ¬ FinImplies Eq358 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_81 : ¬ FinImplies Eq358 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_82 : ¬ FinImplies Eq358 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_83 : ¬ FinImplies Eq358 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_84 : FinImplies Eq358 Eq358 := fun _ _ _ h => h
theorem q_84_85 : ¬ FinImplies Eq358 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_86 : ¬ FinImplies Eq358 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_87 : ¬ FinImplies Eq358 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_88 : ¬ FinImplies Eq358 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_89 : ¬ FinImplies Eq358 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_90 : ¬ FinImplies Eq358 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_91 : ¬ FinImplies Eq358 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_92 : ¬ FinImplies Eq358 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_93 : ¬ FinImplies Eq358 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_94 : ¬ FinImplies Eq358 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_95 : ¬ FinImplies Eq358 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_96 : ¬ FinImplies Eq358 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_97 : ¬ FinImplies Eq358 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq358 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_98 : ¬ FinImplies Eq358 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_99 : ¬ FinImplies Eq358 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_100 : ¬ FinImplies Eq358 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_84_101 : ¬ FinImplies Eq358 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_102 : ¬ FinImplies Eq358 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq358 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_84_103 : ¬ FinImplies Eq358 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq358 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_0 : FinImplies Eq359 Eq0 := (atomic_359_358.toFin.trans atomic_358_0.toFin)
theorem q_85_1 : ¬ FinImplies Eq359 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_2 : ¬ FinImplies Eq359 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_3 : ¬ FinImplies Eq359 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_4 : ¬ FinImplies Eq359 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_5 : ¬ FinImplies Eq359 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_6 : ¬ FinImplies Eq359 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_7 : ¬ FinImplies Eq359 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_8 : ¬ FinImplies Eq359 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_9 : ¬ FinImplies Eq359 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_10 : ¬ FinImplies Eq359 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_11 : ¬ FinImplies Eq359 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_12 : ¬ FinImplies Eq359 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_13 : ¬ FinImplies Eq359 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_14 : ¬ FinImplies Eq359 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_15 : ¬ FinImplies Eq359 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_16 : ¬ FinImplies Eq359 Eq37 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_17 : ¬ FinImplies Eq359 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_18 : ¬ FinImplies Eq359 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_19 : ¬ FinImplies Eq359 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_20 : ¬ FinImplies Eq359 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_21 : ¬ FinImplies Eq359 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_22 : ¬ FinImplies Eq359 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_23 : ¬ FinImplies Eq359 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_24 : ¬ FinImplies Eq359 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_25 : ¬ FinImplies Eq359 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_26 : ¬ FinImplies Eq359 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_27 : ¬ FinImplies Eq359 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_28 : ¬ FinImplies Eq359 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_29 : ¬ FinImplies Eq359 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_30 : ¬ FinImplies Eq359 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_31 : ¬ FinImplies Eq359 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_32 : ¬ FinImplies Eq359 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_33 : ¬ FinImplies Eq359 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_34 : ¬ FinImplies Eq359 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_35 : ¬ FinImplies Eq359 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_36 : ¬ FinImplies Eq359 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_37 : ¬ FinImplies Eq359 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_38 : ¬ FinImplies Eq359 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_39 : ¬ FinImplies Eq359 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_40 : ¬ FinImplies Eq359 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_41 : ¬ FinImplies Eq359 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_42 : ¬ FinImplies Eq359 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_43 : ¬ FinImplies Eq359 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_44 : ¬ FinImplies Eq359 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_45 : ¬ FinImplies Eq359 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_46 : ¬ FinImplies Eq359 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_47 : ¬ FinImplies Eq359 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_48 : ¬ FinImplies Eq359 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_49 : ¬ FinImplies Eq359 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_50 : ¬ FinImplies Eq359 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_51 : ¬ FinImplies Eq359 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_52 : ¬ FinImplies Eq359 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_53 : ¬ FinImplies Eq359 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_54 : ¬ FinImplies Eq359 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_55 : ¬ FinImplies Eq359 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_56 : ¬ FinImplies Eq359 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_57 : ¬ FinImplies Eq359 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_58 : ¬ FinImplies Eq359 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_59 : ¬ FinImplies Eq359 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_60 : ¬ FinImplies Eq359 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_61 : ¬ FinImplies Eq359 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_62 : ¬ FinImplies Eq359 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_63 : ¬ FinImplies Eq359 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_64 : ¬ FinImplies Eq359 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq359 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_65 : FinImplies Eq359 Eq306 := (atomic_359_307.toFin.trans atomic_307_306.toFin)
theorem q_85_66 : FinImplies Eq359 Eq307 := atomic_359_307.toFin
theorem q_85_67 : ¬ FinImplies Eq359 Eq308 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_68 : ¬ FinImplies Eq359 Eq309 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_69 : ¬ FinImplies Eq359 Eq310 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_70 : ¬ FinImplies Eq359 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_71 : ¬ FinImplies Eq359 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_72 : ¬ FinImplies Eq359 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_73 : ¬ FinImplies Eq359 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_74 : ¬ FinImplies Eq359 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_75 : ¬ FinImplies Eq359 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_76 : ¬ FinImplies Eq359 Eq324 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_77 : ¬ FinImplies Eq359 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_78 : ¬ FinImplies Eq359 Eq326 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_79 : ¬ FinImplies Eq359 Eq328 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_80 : ¬ FinImplies Eq359 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_81 : ¬ FinImplies Eq359 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_82 : ¬ FinImplies Eq359 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_83 : ¬ FinImplies Eq359 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_84 : FinImplies Eq359 Eq358 := atomic_359_358.toFin
theorem q_85_85 : FinImplies Eq359 Eq359 := fun _ _ _ h => h
theorem q_85_86 : ¬ FinImplies Eq359 Eq360 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_87 : ¬ FinImplies Eq359 Eq361 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_88 : ¬ FinImplies Eq359 Eq362 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_89 : ¬ FinImplies Eq359 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_90 : ¬ FinImplies Eq359 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_91 : ¬ FinImplies Eq359 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_92 : ¬ FinImplies Eq359 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_93 : ¬ FinImplies Eq359 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_94 : ¬ FinImplies Eq359 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_95 : ¬ FinImplies Eq359 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_96 : ¬ FinImplies Eq359 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_97 : ¬ FinImplies Eq359 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_98 : ¬ FinImplies Eq359 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_99 : ¬ FinImplies Eq359 Eq378 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_100 : ¬ FinImplies Eq359 Eq380 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq359 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_85_101 : ¬ FinImplies Eq359 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_102 : ¬ FinImplies Eq359 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_85_103 : ¬ FinImplies Eq359 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq359 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_80 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_81 (cj : Fin 104) : Bool :=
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
                true
              else
                false

def qRowBool_82 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_83 (cj : Fin 104) : Bool :=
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
                true
          else
            if cj.val < 76 then
              if cj.val < 75 then
                true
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
              true
            else
              if cj.val < 83 then
                false
              else
                true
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

def qRowBool_84 (cj : Fin 104) : Bool :=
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
                false
              else
                false

def qRowBool_85 (cj : Fin 104) : Bool :=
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
