module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 10 (classes 68..73, 624 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_68_0 : FinImplies Eq309 Eq0 := ((atomic_309_308.toFin.trans atomic_308_306.toFin).trans atomic_306_0.toFin)
theorem q_68_1 : ¬ FinImplies Eq309 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_2 : ¬ FinImplies Eq309 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_3 : ¬ FinImplies Eq309 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_4 : ¬ FinImplies Eq309 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_5 : ¬ FinImplies Eq309 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_6 : ¬ FinImplies Eq309 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_7 : ¬ FinImplies Eq309 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_8 : ¬ FinImplies Eq309 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_9 : ¬ FinImplies Eq309 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_10 : ¬ FinImplies Eq309 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_11 : ¬ FinImplies Eq309 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_12 : ¬ FinImplies Eq309 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_13 : ¬ FinImplies Eq309 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_14 : ¬ FinImplies Eq309 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_15 : ¬ FinImplies Eq309 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_16 : ¬ FinImplies Eq309 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_17 : ¬ FinImplies Eq309 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_18 : ¬ FinImplies Eq309 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_19 : ¬ FinImplies Eq309 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_20 : ¬ FinImplies Eq309 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_21 : ¬ FinImplies Eq309 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_22 : ¬ FinImplies Eq309 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_23 : ¬ FinImplies Eq309 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_24 : ¬ FinImplies Eq309 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_25 : ¬ FinImplies Eq309 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_26 : ¬ FinImplies Eq309 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_27 : ¬ FinImplies Eq309 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_28 : ¬ FinImplies Eq309 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_29 : ¬ FinImplies Eq309 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_30 : ¬ FinImplies Eq309 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_31 : ¬ FinImplies Eq309 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_32 : ¬ FinImplies Eq309 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_33 : ¬ FinImplies Eq309 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_34 : ¬ FinImplies Eq309 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_35 : ¬ FinImplies Eq309 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_36 : ¬ FinImplies Eq309 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_37 : ¬ FinImplies Eq309 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_38 : ¬ FinImplies Eq309 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_39 : ¬ FinImplies Eq309 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_40 : ¬ FinImplies Eq309 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_41 : ¬ FinImplies Eq309 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_42 : ¬ FinImplies Eq309 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_43 : ¬ FinImplies Eq309 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_44 : ¬ FinImplies Eq309 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_45 : ¬ FinImplies Eq309 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_46 : ¬ FinImplies Eq309 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_47 : ¬ FinImplies Eq309 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_48 : ¬ FinImplies Eq309 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_49 : ¬ FinImplies Eq309 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_50 : ¬ FinImplies Eq309 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_51 : ¬ FinImplies Eq309 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_52 : ¬ FinImplies Eq309 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_53 : ¬ FinImplies Eq309 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_54 : ¬ FinImplies Eq309 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_55 : ¬ FinImplies Eq309 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_56 : ¬ FinImplies Eq309 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_57 : ¬ FinImplies Eq309 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_58 : ¬ FinImplies Eq309 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_59 : ¬ FinImplies Eq309 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_60 : ¬ FinImplies Eq309 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_61 : ¬ FinImplies Eq309 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_62 : ¬ FinImplies Eq309 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_63 : ¬ FinImplies Eq309 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_64 : ¬ FinImplies Eq309 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_65 : FinImplies Eq309 Eq306 := (atomic_309_308.toFin.trans atomic_308_306.toFin)
theorem q_68_66 : ¬ FinImplies Eq309 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_67 : FinImplies Eq309 Eq308 := atomic_309_308.toFin
theorem q_68_68 : FinImplies Eq309 Eq309 := fun _ _ _ h => h
theorem q_68_69 : ¬ FinImplies Eq309 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_70 : ¬ FinImplies Eq309 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_71 : ¬ FinImplies Eq309 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_72 : ¬ FinImplies Eq309 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_73 : ¬ FinImplies Eq309 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_74 : ¬ FinImplies Eq309 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_75 : ¬ FinImplies Eq309 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq309 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_76 : ¬ FinImplies Eq309 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_77 : ¬ FinImplies Eq309 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_78 : ¬ FinImplies Eq309 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_79 : ¬ FinImplies Eq309 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_80 : ¬ FinImplies Eq309 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_81 : ¬ FinImplies Eq309 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_82 : ¬ FinImplies Eq309 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_83 : ¬ FinImplies Eq309 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_84 : ¬ FinImplies Eq309 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_85 : ¬ FinImplies Eq309 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_86 : ¬ FinImplies Eq309 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_87 : ¬ FinImplies Eq309 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_88 : ¬ FinImplies Eq309 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_89 : ¬ FinImplies Eq309 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_90 : ¬ FinImplies Eq309 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_91 : ¬ FinImplies Eq309 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_92 : ¬ FinImplies Eq309 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_93 : ¬ FinImplies Eq309 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_94 : ¬ FinImplies Eq309 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_95 : ¬ FinImplies Eq309 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_96 : ¬ FinImplies Eq309 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_68_97 : ¬ FinImplies Eq309 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_98 : ¬ FinImplies Eq309 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_99 : ¬ FinImplies Eq309 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_100 : ¬ FinImplies Eq309 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_101 : ¬ FinImplies Eq309 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_102 : ¬ FinImplies Eq309 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_68_103 : ¬ FinImplies Eq309 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq309 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_0 : FinImplies Eq310 Eq0 := ((atomic_310_307.toFin.trans atomic_307_306.toFin).trans atomic_306_0.toFin)
theorem q_69_1 : ¬ FinImplies Eq310 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_2 : ¬ FinImplies Eq310 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_3 : ¬ FinImplies Eq310 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_4 : ¬ FinImplies Eq310 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_5 : ¬ FinImplies Eq310 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_6 : ¬ FinImplies Eq310 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_7 : ¬ FinImplies Eq310 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_8 : ¬ FinImplies Eq310 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_9 : ¬ FinImplies Eq310 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_10 : ¬ FinImplies Eq310 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_11 : ¬ FinImplies Eq310 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_12 : ¬ FinImplies Eq310 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_13 : ¬ FinImplies Eq310 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_14 : ¬ FinImplies Eq310 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_15 : ¬ FinImplies Eq310 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_16 : ¬ FinImplies Eq310 Eq37 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_17 : ¬ FinImplies Eq310 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_18 : ¬ FinImplies Eq310 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_19 : ¬ FinImplies Eq310 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_20 : ¬ FinImplies Eq310 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_21 : ¬ FinImplies Eq310 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_22 : ¬ FinImplies Eq310 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_23 : ¬ FinImplies Eq310 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_24 : ¬ FinImplies Eq310 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_25 : ¬ FinImplies Eq310 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_26 : ¬ FinImplies Eq310 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_27 : ¬ FinImplies Eq310 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_28 : ¬ FinImplies Eq310 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_29 : ¬ FinImplies Eq310 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_30 : ¬ FinImplies Eq310 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_31 : ¬ FinImplies Eq310 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_32 : ¬ FinImplies Eq310 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_33 : ¬ FinImplies Eq310 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_34 : ¬ FinImplies Eq310 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_35 : ¬ FinImplies Eq310 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_36 : ¬ FinImplies Eq310 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_37 : ¬ FinImplies Eq310 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_38 : ¬ FinImplies Eq310 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_39 : ¬ FinImplies Eq310 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_40 : ¬ FinImplies Eq310 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_41 : ¬ FinImplies Eq310 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_42 : ¬ FinImplies Eq310 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_43 : ¬ FinImplies Eq310 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_44 : ¬ FinImplies Eq310 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_45 : ¬ FinImplies Eq310 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_46 : ¬ FinImplies Eq310 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_47 : ¬ FinImplies Eq310 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_48 : ¬ FinImplies Eq310 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_49 : ¬ FinImplies Eq310 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_50 : ¬ FinImplies Eq310 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_51 : ¬ FinImplies Eq310 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_52 : ¬ FinImplies Eq310 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_53 : ¬ FinImplies Eq310 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_54 : ¬ FinImplies Eq310 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_55 : ¬ FinImplies Eq310 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_56 : ¬ FinImplies Eq310 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_57 : ¬ FinImplies Eq310 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_58 : ¬ FinImplies Eq310 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_59 : ¬ FinImplies Eq310 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_60 : ¬ FinImplies Eq310 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_61 : ¬ FinImplies Eq310 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_62 : ¬ FinImplies Eq310 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_63 : ¬ FinImplies Eq310 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_64 : ¬ FinImplies Eq310 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq310 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_65 : FinImplies Eq310 Eq306 := (atomic_310_307.toFin.trans atomic_307_306.toFin)
theorem q_69_66 : FinImplies Eq310 Eq307 := atomic_310_307.toFin
theorem q_69_67 : FinImplies Eq310 Eq308 := (atomic_310_309.toFin.trans atomic_309_308.toFin)
theorem q_69_68 : FinImplies Eq310 Eq309 := atomic_310_309.toFin
theorem q_69_69 : FinImplies Eq310 Eq310 := fun _ _ _ h => h
theorem q_69_70 : ¬ FinImplies Eq310 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_71 : ¬ FinImplies Eq310 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_72 : ¬ FinImplies Eq310 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_73 : ¬ FinImplies Eq310 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_74 : ¬ FinImplies Eq310 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_75 : ¬ FinImplies Eq310 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_76 : ¬ FinImplies Eq310 Eq324 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_77 : ¬ FinImplies Eq310 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_78 : ¬ FinImplies Eq310 Eq326 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_79 : ¬ FinImplies Eq310 Eq328 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_80 : ¬ FinImplies Eq310 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_81 : ¬ FinImplies Eq310 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_82 : ¬ FinImplies Eq310 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_83 : ¬ FinImplies Eq310 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_84 : ¬ FinImplies Eq310 Eq358 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq310 ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_69_85 : ¬ FinImplies Eq310 Eq359 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq310 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_69_86 : ¬ FinImplies Eq310 Eq360 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq310 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_87 : ¬ FinImplies Eq310 Eq361 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_88 : ¬ FinImplies Eq310 Eq362 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_89 : ¬ FinImplies Eq310 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_90 : ¬ FinImplies Eq310 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_91 : ¬ FinImplies Eq310 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_92 : ¬ FinImplies Eq310 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_93 : ¬ FinImplies Eq310 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_94 : ¬ FinImplies Eq310 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_95 : ¬ FinImplies Eq310 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_96 : ¬ FinImplies Eq310 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_97 : ¬ FinImplies Eq310 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_98 : ¬ FinImplies Eq310 Eq377 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq310 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_69_99 : ¬ FinImplies Eq310 Eq378 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_100 : ¬ FinImplies Eq310 Eq380 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq310 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_69_101 : ¬ FinImplies Eq310 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_102 : ¬ FinImplies Eq310 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_69_103 : ¬ FinImplies Eq310 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq310 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_0 : FinImplies Eq311 Eq0 := ((atomic_311_308.toFin.trans atomic_308_306.toFin).trans atomic_306_0.toFin)
theorem q_70_1 : ¬ FinImplies Eq311 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_2 : ¬ FinImplies Eq311 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_3 : ¬ FinImplies Eq311 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_4 : ¬ FinImplies Eq311 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_5 : ¬ FinImplies Eq311 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_6 : ¬ FinImplies Eq311 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_7 : ¬ FinImplies Eq311 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_8 : ¬ FinImplies Eq311 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_9 : ¬ FinImplies Eq311 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_10 : ¬ FinImplies Eq311 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_11 : ¬ FinImplies Eq311 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_12 : ¬ FinImplies Eq311 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_13 : ¬ FinImplies Eq311 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_14 : ¬ FinImplies Eq311 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_15 : ¬ FinImplies Eq311 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_16 : ¬ FinImplies Eq311 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_17 : ¬ FinImplies Eq311 Eq38 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_18 : ¬ FinImplies Eq311 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_19 : ¬ FinImplies Eq311 Eq40 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_20 : ¬ FinImplies Eq311 Eq42 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_21 : ¬ FinImplies Eq311 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_22 : ¬ FinImplies Eq311 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_23 : ¬ FinImplies Eq311 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_24 : ¬ FinImplies Eq311 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_25 : ¬ FinImplies Eq311 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_26 : ¬ FinImplies Eq311 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_27 : ¬ FinImplies Eq311 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_28 : ¬ FinImplies Eq311 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_29 : ¬ FinImplies Eq311 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_30 : ¬ FinImplies Eq311 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_31 : ¬ FinImplies Eq311 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_32 : ¬ FinImplies Eq311 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_33 : ¬ FinImplies Eq311 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_34 : ¬ FinImplies Eq311 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_35 : ¬ FinImplies Eq311 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_36 : ¬ FinImplies Eq311 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_37 : ¬ FinImplies Eq311 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_38 : ¬ FinImplies Eq311 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_39 : ¬ FinImplies Eq311 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_40 : ¬ FinImplies Eq311 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_41 : ¬ FinImplies Eq311 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_42 : ¬ FinImplies Eq311 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_43 : ¬ FinImplies Eq311 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_44 : ¬ FinImplies Eq311 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_45 : ¬ FinImplies Eq311 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_46 : ¬ FinImplies Eq311 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_47 : ¬ FinImplies Eq311 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_48 : ¬ FinImplies Eq311 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_49 : ¬ FinImplies Eq311 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_50 : ¬ FinImplies Eq311 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_51 : ¬ FinImplies Eq311 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_52 : ¬ FinImplies Eq311 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_53 : ¬ FinImplies Eq311 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_54 : ¬ FinImplies Eq311 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_55 : ¬ FinImplies Eq311 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_56 : ¬ FinImplies Eq311 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_57 : ¬ FinImplies Eq311 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_58 : ¬ FinImplies Eq311 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_59 : ¬ FinImplies Eq311 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_60 : ¬ FinImplies Eq311 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_61 : ¬ FinImplies Eq311 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_62 : ¬ FinImplies Eq311 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_63 : ¬ FinImplies Eq311 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_64 : ¬ FinImplies Eq311 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_65 : FinImplies Eq311 Eq306 := (atomic_311_308.toFin.trans atomic_308_306.toFin)
theorem q_70_66 : ¬ FinImplies Eq311 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_67 : FinImplies Eq311 Eq308 := atomic_311_308.toFin
theorem q_70_68 : ¬ FinImplies Eq311 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_69 : ¬ FinImplies Eq311 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_70 : FinImplies Eq311 Eq311 := fun _ _ _ h => h
theorem q_70_71 : ¬ FinImplies Eq311 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_72 : ¬ FinImplies Eq311 Eq313 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_73 : ¬ FinImplies Eq311 Eq314 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_74 : ¬ FinImplies Eq311 Eq317 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_75 : ¬ FinImplies Eq311 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq311 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_76 : ¬ FinImplies Eq311 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_77 : ¬ FinImplies Eq311 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_78 : ¬ FinImplies Eq311 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_79 : ¬ FinImplies Eq311 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_80 : ¬ FinImplies Eq311 Eq331 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_81 : ¬ FinImplies Eq311 Eq332 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_82 : ¬ FinImplies Eq311 Eq334 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_83 : ¬ FinImplies Eq311 Eq335 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_84 : ¬ FinImplies Eq311 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_85 : ¬ FinImplies Eq311 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_86 : ¬ FinImplies Eq311 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_87 : ¬ FinImplies Eq311 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_88 : ¬ FinImplies Eq311 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_89 : ¬ FinImplies Eq311 Eq363 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_90 : ¬ FinImplies Eq311 Eq364 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_91 : ¬ FinImplies Eq311 Eq365 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_92 : ¬ FinImplies Eq311 Eq366 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_93 : ¬ FinImplies Eq311 Eq367 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_94 : ¬ FinImplies Eq311 Eq369 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_95 : ¬ FinImplies Eq311 Eq370 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_70_96 : ¬ FinImplies Eq311 Eq371 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_97 : ¬ FinImplies Eq311 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_98 : ¬ FinImplies Eq311 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_99 : ¬ FinImplies Eq311 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_100 : ¬ FinImplies Eq311 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_101 : ¬ FinImplies Eq311 Eq383 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_102 : ¬ FinImplies Eq311 Eq384 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_70_103 : ¬ FinImplies Eq311 Eq394 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq311 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_0 : FinImplies Eq312 Eq0 := (atomic_312_306.toFin.trans atomic_306_0.toFin)
theorem q_71_1 : ¬ FinImplies Eq312 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_2 : ¬ FinImplies Eq312 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_3 : ¬ FinImplies Eq312 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_4 : ¬ FinImplies Eq312 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_5 : ¬ FinImplies Eq312 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_6 : ¬ FinImplies Eq312 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_7 : ¬ FinImplies Eq312 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_8 : ¬ FinImplies Eq312 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_9 : ¬ FinImplies Eq312 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_10 : ¬ FinImplies Eq312 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_11 : ¬ FinImplies Eq312 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_12 : ¬ FinImplies Eq312 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_13 : ¬ FinImplies Eq312 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_14 : ¬ FinImplies Eq312 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_15 : ¬ FinImplies Eq312 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_16 : ¬ FinImplies Eq312 Eq37 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_17 : ¬ FinImplies Eq312 Eq38 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_18 : ¬ FinImplies Eq312 Eq39 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_19 : ¬ FinImplies Eq312 Eq40 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_20 : ¬ FinImplies Eq312 Eq42 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_21 : ¬ FinImplies Eq312 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_22 : ¬ FinImplies Eq312 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_23 : ¬ FinImplies Eq312 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_24 : ¬ FinImplies Eq312 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_25 : ¬ FinImplies Eq312 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_26 : ¬ FinImplies Eq312 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_27 : ¬ FinImplies Eq312 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_28 : ¬ FinImplies Eq312 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_29 : ¬ FinImplies Eq312 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_30 : ¬ FinImplies Eq312 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_31 : ¬ FinImplies Eq312 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_32 : ¬ FinImplies Eq312 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_33 : ¬ FinImplies Eq312 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_34 : ¬ FinImplies Eq312 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_35 : ¬ FinImplies Eq312 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_36 : ¬ FinImplies Eq312 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_37 : ¬ FinImplies Eq312 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_38 : ¬ FinImplies Eq312 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_39 : ¬ FinImplies Eq312 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_40 : ¬ FinImplies Eq312 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_41 : ¬ FinImplies Eq312 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_42 : ¬ FinImplies Eq312 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_43 : ¬ FinImplies Eq312 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_44 : ¬ FinImplies Eq312 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_45 : ¬ FinImplies Eq312 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_46 : ¬ FinImplies Eq312 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_47 : ¬ FinImplies Eq312 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_48 : ¬ FinImplies Eq312 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_49 : ¬ FinImplies Eq312 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_50 : ¬ FinImplies Eq312 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_51 : ¬ FinImplies Eq312 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_52 : ¬ FinImplies Eq312 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_53 : ¬ FinImplies Eq312 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_54 : ¬ FinImplies Eq312 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_55 : ¬ FinImplies Eq312 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_56 : ¬ FinImplies Eq312 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_57 : ¬ FinImplies Eq312 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_58 : ¬ FinImplies Eq312 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_59 : ¬ FinImplies Eq312 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_60 : ¬ FinImplies Eq312 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_61 : ¬ FinImplies Eq312 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_62 : ¬ FinImplies Eq312 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_63 : ¬ FinImplies Eq312 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_64 : ¬ FinImplies Eq312 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_65 : FinImplies Eq312 Eq306 := atomic_312_306.toFin
theorem q_71_66 : ¬ FinImplies Eq312 Eq307 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_67 : ¬ FinImplies Eq312 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_68 : ¬ FinImplies Eq312 Eq309 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_69 : ¬ FinImplies Eq312 Eq310 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_70 : ¬ FinImplies Eq312 Eq311 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_71 : FinImplies Eq312 Eq312 := fun _ _ _ h => h
theorem q_71_72 : ¬ FinImplies Eq312 Eq313 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_73 : ¬ FinImplies Eq312 Eq314 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_74 : ¬ FinImplies Eq312 Eq317 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_75 : ¬ FinImplies Eq312 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_76 : ¬ FinImplies Eq312 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_77 : ¬ FinImplies Eq312 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_78 : ¬ FinImplies Eq312 Eq326 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_79 : ¬ FinImplies Eq312 Eq328 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_80 : ¬ FinImplies Eq312 Eq331 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_81 : ¬ FinImplies Eq312 Eq332 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_82 : ¬ FinImplies Eq312 Eq334 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_83 : ¬ FinImplies Eq312 Eq335 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_84 : ¬ FinImplies Eq312 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_85 : ¬ FinImplies Eq312 Eq359 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_86 : ¬ FinImplies Eq312 Eq360 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_87 : ¬ FinImplies Eq312 Eq361 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_88 : ¬ FinImplies Eq312 Eq362 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_89 : ¬ FinImplies Eq312 Eq363 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_90 : ¬ FinImplies Eq312 Eq364 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_91 : ¬ FinImplies Eq312 Eq365 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_92 : ¬ FinImplies Eq312 Eq366 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_93 : ¬ FinImplies Eq312 Eq367 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_94 : ¬ FinImplies Eq312 Eq369 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_95 : ¬ FinImplies Eq312 Eq370 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_71_96 : ¬ FinImplies Eq312 Eq371 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_97 : ¬ FinImplies Eq312 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_98 : ¬ FinImplies Eq312 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_99 : ¬ FinImplies Eq312 Eq378 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_100 : ¬ FinImplies Eq312 Eq380 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_101 : ¬ FinImplies Eq312 Eq383 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_102 : ¬ FinImplies Eq312 Eq384 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_71_103 : ¬ FinImplies Eq312 Eq394 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq312 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_0 : FinImplies Eq313 Eq0 := (((atomic_313_39.toFin.trans atomic_39_312.toFin).trans atomic_312_306.toFin).trans atomic_306_0.toFin)
theorem q_72_1 : ¬ FinImplies Eq313 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_2 : ¬ FinImplies Eq313 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_3 : ¬ FinImplies Eq313 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_4 : ¬ FinImplies Eq313 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_5 : ¬ FinImplies Eq313 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_6 : ¬ FinImplies Eq313 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_7 : ¬ FinImplies Eq313 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_8 : ¬ FinImplies Eq313 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_9 : ¬ FinImplies Eq313 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_10 : ¬ FinImplies Eq313 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_11 : ¬ FinImplies Eq313 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_12 : ¬ FinImplies Eq313 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_13 : ¬ FinImplies Eq313 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_14 : ¬ FinImplies Eq313 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_15 : ¬ FinImplies Eq313 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_16 : ¬ FinImplies Eq313 Eq37 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_17 : ¬ FinImplies Eq313 Eq38 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_18 : FinImplies Eq313 Eq39 := atomic_313_39.toFin
theorem q_72_19 : ¬ FinImplies Eq313 Eq40 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_20 : ¬ FinImplies Eq313 Eq42 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_21 : ¬ FinImplies Eq313 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_22 : ¬ FinImplies Eq313 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_23 : ¬ FinImplies Eq313 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_24 : ¬ FinImplies Eq313 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_25 : ¬ FinImplies Eq313 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_26 : ¬ FinImplies Eq313 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_27 : ¬ FinImplies Eq313 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_28 : ¬ FinImplies Eq313 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_29 : ¬ FinImplies Eq313 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_30 : ¬ FinImplies Eq313 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_31 : ¬ FinImplies Eq313 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_32 : ¬ FinImplies Eq313 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_33 : ¬ FinImplies Eq313 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_34 : ¬ FinImplies Eq313 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_35 : ¬ FinImplies Eq313 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_36 : ¬ FinImplies Eq313 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_37 : ¬ FinImplies Eq313 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_38 : ¬ FinImplies Eq313 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_39 : ¬ FinImplies Eq313 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_40 : ¬ FinImplies Eq313 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_41 : ¬ FinImplies Eq313 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_42 : ¬ FinImplies Eq313 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_43 : ¬ FinImplies Eq313 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_44 : ¬ FinImplies Eq313 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_45 : ¬ FinImplies Eq313 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_46 : ¬ FinImplies Eq313 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_47 : ¬ FinImplies Eq313 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_48 : ¬ FinImplies Eq313 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_49 : ¬ FinImplies Eq313 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_50 : ¬ FinImplies Eq313 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_51 : ¬ FinImplies Eq313 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_52 : ¬ FinImplies Eq313 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_53 : ¬ FinImplies Eq313 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_54 : ¬ FinImplies Eq313 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_55 : ¬ FinImplies Eq313 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_56 : ¬ FinImplies Eq313 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_57 : ¬ FinImplies Eq313 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_58 : ¬ FinImplies Eq313 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_59 : ¬ FinImplies Eq313 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_60 : ¬ FinImplies Eq313 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_61 : ¬ FinImplies Eq313 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_62 : ¬ FinImplies Eq313 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_63 : ¬ FinImplies Eq313 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_64 : ¬ FinImplies Eq313 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq313 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_65 : FinImplies Eq313 Eq306 := ((atomic_313_39.toFin.trans atomic_39_312.toFin).trans atomic_312_306.toFin)
theorem q_72_66 : FinImplies Eq313 Eq307 := (atomic_313_310.toFin.trans atomic_310_307.toFin)
theorem q_72_67 : FinImplies Eq313 Eq308 := ((atomic_313_39.toFin.trans atomic_39_309.toFin).trans atomic_309_308.toFin)
theorem q_72_68 : FinImplies Eq313 Eq309 := (atomic_313_39.toFin.trans atomic_39_309.toFin)
theorem q_72_69 : FinImplies Eq313 Eq310 := atomic_313_310.toFin
theorem q_72_70 : FinImplies Eq313 Eq311 := (atomic_313_39.toFin.trans atomic_39_311.toFin)
theorem q_72_71 : FinImplies Eq313 Eq312 := (atomic_313_39.toFin.trans atomic_39_312.toFin)
theorem q_72_72 : FinImplies Eq313 Eq313 := fun _ _ _ h => h
theorem q_72_73 : FinImplies Eq313 Eq314 := (atomic_313_317.toFin.trans atomic_317_314.toFin)
theorem q_72_74 : FinImplies Eq313 Eq317 := atomic_313_317.toFin
theorem q_72_75 : ¬ FinImplies Eq313 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_76 : ¬ FinImplies Eq313 Eq324 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_77 : ¬ FinImplies Eq313 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_78 : ¬ FinImplies Eq313 Eq326 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_79 : ¬ FinImplies Eq313 Eq328 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_80 : ¬ FinImplies Eq313 Eq331 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_81 : ¬ FinImplies Eq313 Eq332 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_82 : ¬ FinImplies Eq313 Eq334 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_83 : ¬ FinImplies Eq313 Eq335 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_84 : ¬ FinImplies Eq313 Eq358 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq313 ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_85 : ¬ FinImplies Eq313 Eq359 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq313 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_86 : ¬ FinImplies Eq313 Eq360 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq313 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_87 : ¬ FinImplies Eq313 Eq361 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_88 : ¬ FinImplies Eq313 Eq362 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_89 : ¬ FinImplies Eq313 Eq363 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_90 : ¬ FinImplies Eq313 Eq364 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq313 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_91 : ¬ FinImplies Eq313 Eq365 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_92 : ¬ FinImplies Eq313 Eq366 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq313 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_93 : ¬ FinImplies Eq313 Eq367 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq313 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_94 : ¬ FinImplies Eq313 Eq369 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_95 : ¬ FinImplies Eq313 Eq370 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq313 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_96 : ¬ FinImplies Eq313 Eq371 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_97 : ¬ FinImplies Eq313 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_98 : ¬ FinImplies Eq313 Eq377 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq313 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_99 : ¬ FinImplies Eq313 Eq378 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_100 : ¬ FinImplies Eq313 Eq380 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_72_101 : ¬ FinImplies Eq313 Eq383 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_72_102 : ¬ FinImplies Eq313 Eq384 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_72_103 : ¬ FinImplies Eq313 Eq394 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq313 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_73_0 : FinImplies Eq314 Eq0 := (atomic_314_306.toFin.trans atomic_306_0.toFin)
theorem q_73_1 : ¬ FinImplies Eq314 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_2 : ¬ FinImplies Eq314 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_3 : ¬ FinImplies Eq314 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_4 : ¬ FinImplies Eq314 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_5 : ¬ FinImplies Eq314 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_6 : ¬ FinImplies Eq314 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_7 : ¬ FinImplies Eq314 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_8 : ¬ FinImplies Eq314 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_9 : ¬ FinImplies Eq314 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_10 : ¬ FinImplies Eq314 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_11 : ¬ FinImplies Eq314 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_12 : ¬ FinImplies Eq314 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_13 : ¬ FinImplies Eq314 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_14 : ¬ FinImplies Eq314 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_15 : ¬ FinImplies Eq314 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_16 : ¬ FinImplies Eq314 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_17 : ¬ FinImplies Eq314 Eq38 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_18 : ¬ FinImplies Eq314 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_19 : ¬ FinImplies Eq314 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_20 : ¬ FinImplies Eq314 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_21 : ¬ FinImplies Eq314 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_22 : ¬ FinImplies Eq314 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_23 : ¬ FinImplies Eq314 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_24 : ¬ FinImplies Eq314 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_25 : ¬ FinImplies Eq314 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_26 : ¬ FinImplies Eq314 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_27 : ¬ FinImplies Eq314 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_28 : ¬ FinImplies Eq314 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_29 : ¬ FinImplies Eq314 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_30 : ¬ FinImplies Eq314 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_31 : ¬ FinImplies Eq314 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_32 : ¬ FinImplies Eq314 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_33 : ¬ FinImplies Eq314 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_34 : ¬ FinImplies Eq314 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_35 : ¬ FinImplies Eq314 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_36 : ¬ FinImplies Eq314 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_37 : ¬ FinImplies Eq314 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_38 : ¬ FinImplies Eq314 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_39 : ¬ FinImplies Eq314 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_40 : ¬ FinImplies Eq314 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_41 : ¬ FinImplies Eq314 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_42 : ¬ FinImplies Eq314 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_43 : ¬ FinImplies Eq314 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_44 : ¬ FinImplies Eq314 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_45 : ¬ FinImplies Eq314 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_46 : ¬ FinImplies Eq314 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_47 : ¬ FinImplies Eq314 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_48 : ¬ FinImplies Eq314 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_49 : ¬ FinImplies Eq314 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_50 : ¬ FinImplies Eq314 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_51 : ¬ FinImplies Eq314 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_52 : ¬ FinImplies Eq314 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_53 : ¬ FinImplies Eq314 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_54 : ¬ FinImplies Eq314 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_55 : ¬ FinImplies Eq314 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_56 : ¬ FinImplies Eq314 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_57 : ¬ FinImplies Eq314 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_58 : ¬ FinImplies Eq314 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_59 : ¬ FinImplies Eq314 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_60 : ¬ FinImplies Eq314 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_61 : ¬ FinImplies Eq314 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_62 : ¬ FinImplies Eq314 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_63 : ¬ FinImplies Eq314 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_64 : ¬ FinImplies Eq314 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq314 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_65 : FinImplies Eq314 Eq306 := atomic_314_306.toFin
theorem q_73_66 : ¬ FinImplies Eq314 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_67 : ¬ FinImplies Eq314 Eq308 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_68 : ¬ FinImplies Eq314 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_69 : ¬ FinImplies Eq314 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_70 : ¬ FinImplies Eq314 Eq311 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_71 : ¬ FinImplies Eq314 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_72 : ¬ FinImplies Eq314 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_73 : FinImplies Eq314 Eq314 := fun _ _ _ h => h
theorem q_73_74 : ¬ FinImplies Eq314 Eq317 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_75 : ¬ FinImplies Eq314 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_76 : ¬ FinImplies Eq314 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_77 : ¬ FinImplies Eq314 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq314 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_78 : ¬ FinImplies Eq314 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_79 : ¬ FinImplies Eq314 Eq328 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_80 : ¬ FinImplies Eq314 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_81 : ¬ FinImplies Eq314 Eq332 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_82 : ¬ FinImplies Eq314 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_83 : ¬ FinImplies Eq314 Eq335 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_84 : ¬ FinImplies Eq314 Eq358 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq314 ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_73_85 : ¬ FinImplies Eq314 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_86 : ¬ FinImplies Eq314 Eq360 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_87 : ¬ FinImplies Eq314 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_88 : ¬ FinImplies Eq314 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_89 : ¬ FinImplies Eq314 Eq363 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_90 : ¬ FinImplies Eq314 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_91 : ¬ FinImplies Eq314 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_92 : ¬ FinImplies Eq314 Eq366 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_93 : ¬ FinImplies Eq314 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_94 : ¬ FinImplies Eq314 Eq369 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_95 : ¬ FinImplies Eq314 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_73_96 : ¬ FinImplies Eq314 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_97 : ¬ FinImplies Eq314 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq314 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_98 : ¬ FinImplies Eq314 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_99 : ¬ FinImplies Eq314 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_100 : ¬ FinImplies Eq314 Eq380 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_101 : ¬ FinImplies Eq314 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_102 : ¬ FinImplies Eq314 Eq384 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_73_103 : ¬ FinImplies Eq314 Eq394 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq314 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_68 (cj : Fin 104) : Bool :=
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
              true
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

def qRowBool_69 (cj : Fin 104) : Bool :=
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

def qRowBool_70 (cj : Fin 104) : Bool :=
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

def qRowBool_71 (cj : Fin 104) : Bool :=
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

def qRowBool_72 (cj : Fin 104) : Bool :=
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

def qRowBool_73 (cj : Fin 104) : Bool :=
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
                true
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
