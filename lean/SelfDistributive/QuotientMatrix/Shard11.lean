module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 11 (classes 74..79, 624 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_74_0 : FinImplies Eq317 Eq0 := ((atomic_317_314.toFin.trans atomic_314_306.toFin).trans atomic_306_0.toFin)
theorem q_74_1 : ¬ FinImplies Eq317 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_2 : ¬ FinImplies Eq317 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_3 : ¬ FinImplies Eq317 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_4 : ¬ FinImplies Eq317 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_5 : ¬ FinImplies Eq317 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_6 : ¬ FinImplies Eq317 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_7 : ¬ FinImplies Eq317 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_8 : ¬ FinImplies Eq317 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_9 : ¬ FinImplies Eq317 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_10 : ¬ FinImplies Eq317 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_11 : ¬ FinImplies Eq317 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_12 : ¬ FinImplies Eq317 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_13 : ¬ FinImplies Eq317 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_14 : ¬ FinImplies Eq317 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_15 : ¬ FinImplies Eq317 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_16 : ¬ FinImplies Eq317 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_17 : ¬ FinImplies Eq317 Eq38 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_74_18 : ¬ FinImplies Eq317 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_19 : ¬ FinImplies Eq317 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_20 : ¬ FinImplies Eq317 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_21 : ¬ FinImplies Eq317 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_22 : ¬ FinImplies Eq317 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_23 : ¬ FinImplies Eq317 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_24 : ¬ FinImplies Eq317 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_25 : ¬ FinImplies Eq317 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_26 : ¬ FinImplies Eq317 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_27 : ¬ FinImplies Eq317 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_28 : ¬ FinImplies Eq317 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_29 : ¬ FinImplies Eq317 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_30 : ¬ FinImplies Eq317 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_31 : ¬ FinImplies Eq317 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_32 : ¬ FinImplies Eq317 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_33 : ¬ FinImplies Eq317 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_34 : ¬ FinImplies Eq317 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_35 : ¬ FinImplies Eq317 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_36 : ¬ FinImplies Eq317 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_37 : ¬ FinImplies Eq317 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_38 : ¬ FinImplies Eq317 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_39 : ¬ FinImplies Eq317 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_40 : ¬ FinImplies Eq317 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_41 : ¬ FinImplies Eq317 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_42 : ¬ FinImplies Eq317 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_43 : ¬ FinImplies Eq317 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_44 : ¬ FinImplies Eq317 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_45 : ¬ FinImplies Eq317 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_46 : ¬ FinImplies Eq317 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_47 : ¬ FinImplies Eq317 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_48 : ¬ FinImplies Eq317 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_49 : ¬ FinImplies Eq317 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_50 : ¬ FinImplies Eq317 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_51 : ¬ FinImplies Eq317 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_52 : ¬ FinImplies Eq317 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_53 : ¬ FinImplies Eq317 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_54 : ¬ FinImplies Eq317 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_55 : ¬ FinImplies Eq317 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_56 : ¬ FinImplies Eq317 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_57 : ¬ FinImplies Eq317 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_58 : ¬ FinImplies Eq317 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_59 : ¬ FinImplies Eq317 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_60 : ¬ FinImplies Eq317 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_61 : ¬ FinImplies Eq317 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_62 : ¬ FinImplies Eq317 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_63 : ¬ FinImplies Eq317 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_64 : ¬ FinImplies Eq317 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq317 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_65 : FinImplies Eq317 Eq306 := (atomic_317_314.toFin.trans atomic_314_306.toFin)
theorem q_74_66 : ¬ FinImplies Eq317 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_67 : FinImplies Eq317 Eq308 := (atomic_317_311.toFin.trans atomic_311_308.toFin)
theorem q_74_68 : ¬ FinImplies Eq317 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_69 : ¬ FinImplies Eq317 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_70 : FinImplies Eq317 Eq311 := atomic_317_311.toFin
theorem q_74_71 : ¬ FinImplies Eq317 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_72 : ¬ FinImplies Eq317 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_73 : FinImplies Eq317 Eq314 := atomic_317_314.toFin
theorem q_74_74 : FinImplies Eq317 Eq317 := fun _ _ _ h => h
theorem q_74_75 : ¬ FinImplies Eq317 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_76 : ¬ FinImplies Eq317 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_77 : ¬ FinImplies Eq317 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_78 : ¬ FinImplies Eq317 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_79 : ¬ FinImplies Eq317 Eq328 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_80 : ¬ FinImplies Eq317 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_81 : ¬ FinImplies Eq317 Eq332 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_82 : ¬ FinImplies Eq317 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_83 : ¬ FinImplies Eq317 Eq335 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_84 : ¬ FinImplies Eq317 Eq358 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq317 ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_74_85 : ¬ FinImplies Eq317 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_86 : ¬ FinImplies Eq317 Eq360 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq317 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_87 : ¬ FinImplies Eq317 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_88 : ¬ FinImplies Eq317 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_89 : ¬ FinImplies Eq317 Eq363 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_74_90 : ¬ FinImplies Eq317 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_91 : ¬ FinImplies Eq317 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_92 : ¬ FinImplies Eq317 Eq366 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq317 ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_93 : ¬ FinImplies Eq317 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_94 : ¬ FinImplies Eq317 Eq369 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_95 : ¬ FinImplies Eq317 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_96 : ¬ FinImplies Eq317 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_97 : ¬ FinImplies Eq317 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_98 : ¬ FinImplies Eq317 Eq377 := by
  intro h; have hb := @h 3 model12Magma model12_isShelf model12_sat_Eq317 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_74_99 : ¬ FinImplies Eq317 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_100 : ¬ FinImplies Eq317 Eq380 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_74_101 : ¬ FinImplies Eq317 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq317 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_102 : ¬ FinImplies Eq317 Eq384 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_74_103 : ¬ FinImplies Eq317 Eq394 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq317 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_75_0 : FinImplies Eq322 Eq0 := (atomic_322_306.toFin.trans atomic_306_0.toFin)
theorem q_75_1 : ¬ FinImplies Eq322 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_2 : ¬ FinImplies Eq322 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_3 : ¬ FinImplies Eq322 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_4 : ¬ FinImplies Eq322 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_5 : ¬ FinImplies Eq322 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_6 : ¬ FinImplies Eq322 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_7 : ¬ FinImplies Eq322 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_8 : ¬ FinImplies Eq322 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_9 : ¬ FinImplies Eq322 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_10 : ¬ FinImplies Eq322 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_11 : ¬ FinImplies Eq322 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_12 : ¬ FinImplies Eq322 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_13 : ¬ FinImplies Eq322 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_14 : ¬ FinImplies Eq322 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_15 : ¬ FinImplies Eq322 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_16 : ¬ FinImplies Eq322 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_17 : ¬ FinImplies Eq322 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_18 : ¬ FinImplies Eq322 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_19 : ¬ FinImplies Eq322 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_20 : ¬ FinImplies Eq322 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_21 : ¬ FinImplies Eq322 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_22 : ¬ FinImplies Eq322 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_23 : ¬ FinImplies Eq322 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_24 : ¬ FinImplies Eq322 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_25 : ¬ FinImplies Eq322 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_26 : ¬ FinImplies Eq322 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_27 : ¬ FinImplies Eq322 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_28 : ¬ FinImplies Eq322 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_29 : ¬ FinImplies Eq322 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_30 : ¬ FinImplies Eq322 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_31 : ¬ FinImplies Eq322 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_32 : ¬ FinImplies Eq322 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_33 : ¬ FinImplies Eq322 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_34 : ¬ FinImplies Eq322 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_35 : ¬ FinImplies Eq322 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_36 : ¬ FinImplies Eq322 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_37 : ¬ FinImplies Eq322 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_38 : ¬ FinImplies Eq322 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_39 : ¬ FinImplies Eq322 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_40 : ¬ FinImplies Eq322 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_41 : ¬ FinImplies Eq322 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_42 : ¬ FinImplies Eq322 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_43 : ¬ FinImplies Eq322 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_44 : ¬ FinImplies Eq322 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_45 : ¬ FinImplies Eq322 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_46 : ¬ FinImplies Eq322 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_47 : ¬ FinImplies Eq322 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_48 : ¬ FinImplies Eq322 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_49 : ¬ FinImplies Eq322 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_50 : ¬ FinImplies Eq322 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_51 : ¬ FinImplies Eq322 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_52 : ¬ FinImplies Eq322 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_53 : ¬ FinImplies Eq322 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_54 : ¬ FinImplies Eq322 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_55 : ¬ FinImplies Eq322 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_56 : ¬ FinImplies Eq322 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_57 : ¬ FinImplies Eq322 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_58 : ¬ FinImplies Eq322 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_59 : ¬ FinImplies Eq322 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_60 : ¬ FinImplies Eq322 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_61 : ¬ FinImplies Eq322 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_62 : ¬ FinImplies Eq322 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_63 : ¬ FinImplies Eq322 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_64 : ¬ FinImplies Eq322 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_65 : FinImplies Eq322 Eq306 := atomic_322_306.toFin
theorem q_75_66 : ¬ FinImplies Eq322 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_67 : ¬ FinImplies Eq322 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_68 : ¬ FinImplies Eq322 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_69 : ¬ FinImplies Eq322 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_70 : ¬ FinImplies Eq322 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_71 : ¬ FinImplies Eq322 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_72 : ¬ FinImplies Eq322 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_73 : ¬ FinImplies Eq322 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_74 : ¬ FinImplies Eq322 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_75 : FinImplies Eq322 Eq322 := fun _ _ _ h => h
theorem q_75_76 : ¬ FinImplies Eq322 Eq324 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_77 : ¬ FinImplies Eq322 Eq325 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_78 : ¬ FinImplies Eq322 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_79 : ¬ FinImplies Eq322 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_80 : ¬ FinImplies Eq322 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_81 : ¬ FinImplies Eq322 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_82 : ¬ FinImplies Eq322 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_83 : ¬ FinImplies Eq322 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_84 : ¬ FinImplies Eq322 Eq358 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq322 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_85 : ¬ FinImplies Eq322 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_86 : ¬ FinImplies Eq322 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_87 : ¬ FinImplies Eq322 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_88 : ¬ FinImplies Eq322 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_89 : ¬ FinImplies Eq322 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_90 : ¬ FinImplies Eq322 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_91 : ¬ FinImplies Eq322 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_92 : ¬ FinImplies Eq322 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_93 : ¬ FinImplies Eq322 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_94 : ¬ FinImplies Eq322 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_95 : ¬ FinImplies Eq322 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_96 : ¬ FinImplies Eq322 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_97 : ¬ FinImplies Eq322 Eq374 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq322 ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_98 : ¬ FinImplies Eq322 Eq377 := by
  intro h; have hb := @h 2 model3Magma model3_isShelf model3_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_99 : ¬ FinImplies Eq322 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_100 : ¬ FinImplies Eq322 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_75_101 : ¬ FinImplies Eq322 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_102 : ¬ FinImplies Eq322 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq322 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_75_103 : ¬ FinImplies Eq322 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq322 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_0 : FinImplies Eq324 Eq0 := ((atomic_324_325.toFin.trans atomic_325_306.toFin).trans atomic_306_0.toFin)
theorem q_76_1 : ¬ FinImplies Eq324 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_2 : ¬ FinImplies Eq324 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_3 : ¬ FinImplies Eq324 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_4 : ¬ FinImplies Eq324 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_5 : ¬ FinImplies Eq324 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_6 : ¬ FinImplies Eq324 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_7 : ¬ FinImplies Eq324 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_8 : ¬ FinImplies Eq324 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_9 : ¬ FinImplies Eq324 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_10 : ¬ FinImplies Eq324 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_11 : ¬ FinImplies Eq324 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_12 : ¬ FinImplies Eq324 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_13 : ¬ FinImplies Eq324 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_14 : ¬ FinImplies Eq324 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_15 : ¬ FinImplies Eq324 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_16 : ¬ FinImplies Eq324 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_17 : ¬ FinImplies Eq324 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_18 : ¬ FinImplies Eq324 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_19 : ¬ FinImplies Eq324 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_20 : ¬ FinImplies Eq324 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_21 : ¬ FinImplies Eq324 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_22 : ¬ FinImplies Eq324 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_23 : ¬ FinImplies Eq324 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_24 : ¬ FinImplies Eq324 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_25 : ¬ FinImplies Eq324 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_26 : ¬ FinImplies Eq324 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_27 : ¬ FinImplies Eq324 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_28 : ¬ FinImplies Eq324 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_29 : ¬ FinImplies Eq324 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_30 : ¬ FinImplies Eq324 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_31 : ¬ FinImplies Eq324 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_32 : ¬ FinImplies Eq324 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_33 : ¬ FinImplies Eq324 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_34 : ¬ FinImplies Eq324 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_35 : ¬ FinImplies Eq324 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_36 : ¬ FinImplies Eq324 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_37 : ¬ FinImplies Eq324 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_38 : ¬ FinImplies Eq324 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_39 : ¬ FinImplies Eq324 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_40 : ¬ FinImplies Eq324 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_41 : ¬ FinImplies Eq324 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_42 : ¬ FinImplies Eq324 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_43 : ¬ FinImplies Eq324 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_44 : ¬ FinImplies Eq324 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_45 : ¬ FinImplies Eq324 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_46 : ¬ FinImplies Eq324 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_47 : ¬ FinImplies Eq324 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_48 : ¬ FinImplies Eq324 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_49 : ¬ FinImplies Eq324 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_50 : ¬ FinImplies Eq324 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_51 : ¬ FinImplies Eq324 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_52 : ¬ FinImplies Eq324 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_53 : ¬ FinImplies Eq324 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_54 : ¬ FinImplies Eq324 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_55 : ¬ FinImplies Eq324 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_56 : ¬ FinImplies Eq324 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_57 : ¬ FinImplies Eq324 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_58 : ¬ FinImplies Eq324 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_59 : ¬ FinImplies Eq324 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_60 : ¬ FinImplies Eq324 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_61 : ¬ FinImplies Eq324 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_62 : ¬ FinImplies Eq324 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_63 : ¬ FinImplies Eq324 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_64 : ¬ FinImplies Eq324 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_65 : FinImplies Eq324 Eq306 := (atomic_324_325.toFin.trans atomic_325_306.toFin)
theorem q_76_66 : ¬ FinImplies Eq324 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_67 : ¬ FinImplies Eq324 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_68 : ¬ FinImplies Eq324 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_69 : ¬ FinImplies Eq324 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_70 : ¬ FinImplies Eq324 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_71 : ¬ FinImplies Eq324 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_72 : ¬ FinImplies Eq324 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_73 : ¬ FinImplies Eq324 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_74 : ¬ FinImplies Eq324 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_75 : ¬ FinImplies Eq324 Eq322 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq324 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_76_76 : FinImplies Eq324 Eq324 := fun _ _ _ h => h
theorem q_76_77 : FinImplies Eq324 Eq325 := atomic_324_325.toFin
theorem q_76_78 : ¬ FinImplies Eq324 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_79 : ¬ FinImplies Eq324 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_80 : ¬ FinImplies Eq324 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_81 : ¬ FinImplies Eq324 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_82 : ¬ FinImplies Eq324 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_83 : ¬ FinImplies Eq324 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_84 : FinImplies Eq324 Eq358 := (atomic_324_325.toFin.trans atomic_325_358.toFin)
theorem q_76_85 : ¬ FinImplies Eq324 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_86 : ¬ FinImplies Eq324 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_87 : ¬ FinImplies Eq324 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_88 : ¬ FinImplies Eq324 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_89 : ¬ FinImplies Eq324 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_90 : ¬ FinImplies Eq324 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_91 : ¬ FinImplies Eq324 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_92 : ¬ FinImplies Eq324 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_93 : ¬ FinImplies Eq324 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_94 : ¬ FinImplies Eq324 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_95 : ¬ FinImplies Eq324 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_96 : ¬ FinImplies Eq324 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_97 : ¬ FinImplies Eq324 Eq374 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_98 : ¬ FinImplies Eq324 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq324 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_99 : ¬ FinImplies Eq324 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_100 : ¬ FinImplies Eq324 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_76_101 : ¬ FinImplies Eq324 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_102 : ¬ FinImplies Eq324 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq324 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_76_103 : ¬ FinImplies Eq324 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq324 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_0 : FinImplies Eq325 Eq0 := (atomic_325_306.toFin.trans atomic_306_0.toFin)
theorem q_77_1 : ¬ FinImplies Eq325 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_2 : ¬ FinImplies Eq325 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_3 : ¬ FinImplies Eq325 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_4 : ¬ FinImplies Eq325 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_5 : ¬ FinImplies Eq325 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_6 : ¬ FinImplies Eq325 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_7 : ¬ FinImplies Eq325 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_8 : ¬ FinImplies Eq325 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_9 : ¬ FinImplies Eq325 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_10 : ¬ FinImplies Eq325 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_11 : ¬ FinImplies Eq325 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_12 : ¬ FinImplies Eq325 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_13 : ¬ FinImplies Eq325 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_14 : ¬ FinImplies Eq325 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_15 : ¬ FinImplies Eq325 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_16 : ¬ FinImplies Eq325 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_17 : ¬ FinImplies Eq325 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_18 : ¬ FinImplies Eq325 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_19 : ¬ FinImplies Eq325 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_20 : ¬ FinImplies Eq325 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_21 : ¬ FinImplies Eq325 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_22 : ¬ FinImplies Eq325 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_23 : ¬ FinImplies Eq325 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_24 : ¬ FinImplies Eq325 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_25 : ¬ FinImplies Eq325 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_26 : ¬ FinImplies Eq325 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_27 : ¬ FinImplies Eq325 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_28 : ¬ FinImplies Eq325 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_29 : ¬ FinImplies Eq325 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_30 : ¬ FinImplies Eq325 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_31 : ¬ FinImplies Eq325 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_32 : ¬ FinImplies Eq325 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_33 : ¬ FinImplies Eq325 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_34 : ¬ FinImplies Eq325 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_35 : ¬ FinImplies Eq325 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_36 : ¬ FinImplies Eq325 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_37 : ¬ FinImplies Eq325 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_38 : ¬ FinImplies Eq325 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_39 : ¬ FinImplies Eq325 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_40 : ¬ FinImplies Eq325 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_41 : ¬ FinImplies Eq325 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_42 : ¬ FinImplies Eq325 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_43 : ¬ FinImplies Eq325 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_44 : ¬ FinImplies Eq325 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_45 : ¬ FinImplies Eq325 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_46 : ¬ FinImplies Eq325 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_47 : ¬ FinImplies Eq325 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_48 : ¬ FinImplies Eq325 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_49 : ¬ FinImplies Eq325 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_50 : ¬ FinImplies Eq325 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_51 : ¬ FinImplies Eq325 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_52 : ¬ FinImplies Eq325 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_53 : ¬ FinImplies Eq325 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_54 : ¬ FinImplies Eq325 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_55 : ¬ FinImplies Eq325 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_56 : ¬ FinImplies Eq325 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_57 : ¬ FinImplies Eq325 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_58 : ¬ FinImplies Eq325 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_59 : ¬ FinImplies Eq325 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_60 : ¬ FinImplies Eq325 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_61 : ¬ FinImplies Eq325 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_62 : ¬ FinImplies Eq325 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_63 : ¬ FinImplies Eq325 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_64 : ¬ FinImplies Eq325 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_65 : FinImplies Eq325 Eq306 := atomic_325_306.toFin
theorem q_77_66 : ¬ FinImplies Eq325 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_67 : ¬ FinImplies Eq325 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_68 : ¬ FinImplies Eq325 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_69 : ¬ FinImplies Eq325 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_70 : ¬ FinImplies Eq325 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_71 : ¬ FinImplies Eq325 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_72 : ¬ FinImplies Eq325 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_73 : ¬ FinImplies Eq325 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_74 : ¬ FinImplies Eq325 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_75 : ¬ FinImplies Eq325 Eq322 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_76 : ¬ FinImplies Eq325 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_77 : FinImplies Eq325 Eq325 := fun _ _ _ h => h
theorem q_77_78 : ¬ FinImplies Eq325 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_79 : ¬ FinImplies Eq325 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_80 : ¬ FinImplies Eq325 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_81 : ¬ FinImplies Eq325 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_82 : ¬ FinImplies Eq325 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_83 : ¬ FinImplies Eq325 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_84 : FinImplies Eq325 Eq358 := atomic_325_358.toFin
theorem q_77_85 : ¬ FinImplies Eq325 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_86 : ¬ FinImplies Eq325 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_87 : ¬ FinImplies Eq325 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_88 : ¬ FinImplies Eq325 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_89 : ¬ FinImplies Eq325 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_90 : ¬ FinImplies Eq325 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_91 : ¬ FinImplies Eq325 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_92 : ¬ FinImplies Eq325 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_93 : ¬ FinImplies Eq325 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_94 : ¬ FinImplies Eq325 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_95 : ¬ FinImplies Eq325 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_96 : ¬ FinImplies Eq325 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_97 : ¬ FinImplies Eq325 Eq374 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_98 : ¬ FinImplies Eq325 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_99 : ¬ FinImplies Eq325 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_100 : ¬ FinImplies Eq325 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_77_101 : ¬ FinImplies Eq325 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_102 : ¬ FinImplies Eq325 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq325 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_77_103 : ¬ FinImplies Eq325 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq325 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_0 : FinImplies Eq326 Eq0 := ((atomic_326_307.toFin.trans atomic_307_306.toFin).trans atomic_306_0.toFin)
theorem q_78_1 : ¬ FinImplies Eq326 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_2 : ¬ FinImplies Eq326 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_3 : ¬ FinImplies Eq326 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_4 : ¬ FinImplies Eq326 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_5 : ¬ FinImplies Eq326 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_6 : ¬ FinImplies Eq326 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_7 : ¬ FinImplies Eq326 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_8 : ¬ FinImplies Eq326 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_9 : ¬ FinImplies Eq326 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_10 : ¬ FinImplies Eq326 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_11 : ¬ FinImplies Eq326 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_12 : ¬ FinImplies Eq326 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_13 : ¬ FinImplies Eq326 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_14 : ¬ FinImplies Eq326 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_15 : ¬ FinImplies Eq326 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_16 : ¬ FinImplies Eq326 Eq37 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_17 : ¬ FinImplies Eq326 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_18 : ¬ FinImplies Eq326 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_19 : ¬ FinImplies Eq326 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_20 : ¬ FinImplies Eq326 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_21 : ¬ FinImplies Eq326 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_22 : ¬ FinImplies Eq326 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_23 : ¬ FinImplies Eq326 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_24 : ¬ FinImplies Eq326 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_25 : ¬ FinImplies Eq326 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_26 : ¬ FinImplies Eq326 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_27 : ¬ FinImplies Eq326 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_28 : ¬ FinImplies Eq326 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_29 : ¬ FinImplies Eq326 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_30 : ¬ FinImplies Eq326 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_31 : ¬ FinImplies Eq326 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_32 : ¬ FinImplies Eq326 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_33 : ¬ FinImplies Eq326 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_34 : ¬ FinImplies Eq326 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_35 : ¬ FinImplies Eq326 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_36 : ¬ FinImplies Eq326 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_37 : ¬ FinImplies Eq326 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_38 : ¬ FinImplies Eq326 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_39 : ¬ FinImplies Eq326 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_40 : ¬ FinImplies Eq326 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_41 : ¬ FinImplies Eq326 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_42 : ¬ FinImplies Eq326 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_43 : ¬ FinImplies Eq326 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_44 : ¬ FinImplies Eq326 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_45 : ¬ FinImplies Eq326 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_46 : ¬ FinImplies Eq326 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_47 : ¬ FinImplies Eq326 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_48 : ¬ FinImplies Eq326 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_49 : ¬ FinImplies Eq326 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_50 : ¬ FinImplies Eq326 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_51 : ¬ FinImplies Eq326 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_52 : ¬ FinImplies Eq326 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_53 : ¬ FinImplies Eq326 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_54 : ¬ FinImplies Eq326 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_55 : ¬ FinImplies Eq326 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_56 : ¬ FinImplies Eq326 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_57 : ¬ FinImplies Eq326 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_58 : ¬ FinImplies Eq326 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_59 : ¬ FinImplies Eq326 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_60 : ¬ FinImplies Eq326 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_61 : ¬ FinImplies Eq326 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_62 : ¬ FinImplies Eq326 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_63 : ¬ FinImplies Eq326 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_64 : ¬ FinImplies Eq326 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_65 : FinImplies Eq326 Eq306 := (atomic_326_307.toFin.trans atomic_307_306.toFin)
theorem q_78_66 : FinImplies Eq326 Eq307 := atomic_326_307.toFin
theorem q_78_67 : ¬ FinImplies Eq326 Eq308 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_68 : ¬ FinImplies Eq326 Eq309 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_69 : ¬ FinImplies Eq326 Eq310 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_70 : ¬ FinImplies Eq326 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_71 : ¬ FinImplies Eq326 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_72 : ¬ FinImplies Eq326 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_73 : ¬ FinImplies Eq326 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_74 : ¬ FinImplies Eq326 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_75 : ¬ FinImplies Eq326 Eq322 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_76 : FinImplies Eq326 Eq324 := atomic_326_324.toFin
theorem q_78_77 : FinImplies Eq326 Eq325 := (atomic_326_324.toFin.trans atomic_324_325.toFin)
theorem q_78_78 : FinImplies Eq326 Eq326 := fun _ _ _ h => h
theorem q_78_79 : ¬ FinImplies Eq326 Eq328 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_80 : ¬ FinImplies Eq326 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_81 : ¬ FinImplies Eq326 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_82 : ¬ FinImplies Eq326 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_83 : ¬ FinImplies Eq326 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_84 : FinImplies Eq326 Eq358 := ((atomic_326_324.toFin.trans atomic_324_325.toFin).trans atomic_325_358.toFin)
theorem q_78_85 : ¬ FinImplies Eq326 Eq359 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_86 : ¬ FinImplies Eq326 Eq360 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_87 : ¬ FinImplies Eq326 Eq361 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_88 : ¬ FinImplies Eq326 Eq362 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_89 : ¬ FinImplies Eq326 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_90 : ¬ FinImplies Eq326 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_91 : ¬ FinImplies Eq326 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_92 : ¬ FinImplies Eq326 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_93 : ¬ FinImplies Eq326 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_94 : ¬ FinImplies Eq326 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_95 : ¬ FinImplies Eq326 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_96 : ¬ FinImplies Eq326 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_97 : ¬ FinImplies Eq326 Eq374 := by
  intro h; have hb := @h 4 model19Magma model19_isShelf model19_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_98 : ¬ FinImplies Eq326 Eq377 := by
  intro h; have hb := @h 3 model10Magma model10_isShelf model10_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_78_99 : ¬ FinImplies Eq326 Eq378 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_100 : ¬ FinImplies Eq326 Eq380 := by
  intro h; have hb := @h 3 model9Magma model9_isShelf model9_sat_Eq326 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_78_101 : ¬ FinImplies Eq326 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_102 : ¬ FinImplies Eq326 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_78_103 : ¬ FinImplies Eq326 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq326 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_0 : FinImplies Eq328 Eq0 := ((atomic_328_308.toFin.trans atomic_308_306.toFin).trans atomic_306_0.toFin)
theorem q_79_1 : ¬ FinImplies Eq328 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_2 : ¬ FinImplies Eq328 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_3 : ¬ FinImplies Eq328 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_4 : ¬ FinImplies Eq328 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_5 : ¬ FinImplies Eq328 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_6 : ¬ FinImplies Eq328 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_7 : ¬ FinImplies Eq328 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_8 : ¬ FinImplies Eq328 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_9 : ¬ FinImplies Eq328 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_10 : ¬ FinImplies Eq328 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_11 : ¬ FinImplies Eq328 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_12 : ¬ FinImplies Eq328 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_13 : ¬ FinImplies Eq328 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_14 : ¬ FinImplies Eq328 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_15 : ¬ FinImplies Eq328 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_16 : ¬ FinImplies Eq328 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_17 : ¬ FinImplies Eq328 Eq38 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_18 : ¬ FinImplies Eq328 Eq39 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_19 : ¬ FinImplies Eq328 Eq40 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_20 : ¬ FinImplies Eq328 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_21 : ¬ FinImplies Eq328 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_22 : ¬ FinImplies Eq328 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_23 : ¬ FinImplies Eq328 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_24 : ¬ FinImplies Eq328 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_25 : ¬ FinImplies Eq328 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_26 : ¬ FinImplies Eq328 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_27 : ¬ FinImplies Eq328 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_28 : ¬ FinImplies Eq328 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_29 : ¬ FinImplies Eq328 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_30 : ¬ FinImplies Eq328 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_31 : ¬ FinImplies Eq328 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_32 : ¬ FinImplies Eq328 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_33 : ¬ FinImplies Eq328 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_34 : ¬ FinImplies Eq328 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_35 : ¬ FinImplies Eq328 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_36 : ¬ FinImplies Eq328 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_37 : ¬ FinImplies Eq328 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_38 : ¬ FinImplies Eq328 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_39 : ¬ FinImplies Eq328 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_40 : ¬ FinImplies Eq328 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_41 : ¬ FinImplies Eq328 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_42 : ¬ FinImplies Eq328 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_43 : ¬ FinImplies Eq328 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_44 : ¬ FinImplies Eq328 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_45 : ¬ FinImplies Eq328 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_46 : ¬ FinImplies Eq328 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_47 : ¬ FinImplies Eq328 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_48 : ¬ FinImplies Eq328 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_49 : ¬ FinImplies Eq328 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_50 : ¬ FinImplies Eq328 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_51 : ¬ FinImplies Eq328 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_52 : ¬ FinImplies Eq328 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_53 : ¬ FinImplies Eq328 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_54 : ¬ FinImplies Eq328 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_55 : ¬ FinImplies Eq328 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_56 : ¬ FinImplies Eq328 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_57 : ¬ FinImplies Eq328 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_58 : ¬ FinImplies Eq328 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_59 : ¬ FinImplies Eq328 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_60 : ¬ FinImplies Eq328 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_61 : ¬ FinImplies Eq328 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_62 : ¬ FinImplies Eq328 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_63 : ¬ FinImplies Eq328 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_64 : ¬ FinImplies Eq328 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq328 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_65 : FinImplies Eq328 Eq306 := (atomic_328_308.toFin.trans atomic_308_306.toFin)
theorem q_79_66 : ¬ FinImplies Eq328 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_67 : FinImplies Eq328 Eq308 := atomic_328_308.toFin
theorem q_79_68 : ¬ FinImplies Eq328 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_69 : ¬ FinImplies Eq328 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_70 : ¬ FinImplies Eq328 Eq311 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_71 : ¬ FinImplies Eq328 Eq312 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_72 : ¬ FinImplies Eq328 Eq313 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_73 : ¬ FinImplies Eq328 Eq314 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_74 : ¬ FinImplies Eq328 Eq317 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_75 : FinImplies Eq328 Eq322 := atomic_328_322.toFin
theorem q_79_76 : ¬ FinImplies Eq328 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_77 : FinImplies Eq328 Eq325 := atomic_328_325.toFin
theorem q_79_78 : ¬ FinImplies Eq328 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_79 : FinImplies Eq328 Eq328 := fun _ _ _ h => h
theorem q_79_80 : ¬ FinImplies Eq328 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_81 : ¬ FinImplies Eq328 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_82 : ¬ FinImplies Eq328 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_83 : ¬ FinImplies Eq328 Eq335 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_84 : FinImplies Eq328 Eq358 := (atomic_328_325.toFin.trans atomic_325_358.toFin)
theorem q_79_85 : ¬ FinImplies Eq328 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_86 : FinImplies Eq328 Eq360 := (atomic_328_380.toFin.trans atomic_380_360.toFin)
theorem q_79_87 : ¬ FinImplies Eq328 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_88 : ¬ FinImplies Eq328 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_89 : ¬ FinImplies Eq328 Eq363 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_90 : ¬ FinImplies Eq328 Eq364 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_91 : ¬ FinImplies Eq328 Eq365 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_92 : ¬ FinImplies Eq328 Eq366 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_93 : ¬ FinImplies Eq328 Eq367 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_94 : ¬ FinImplies Eq328 Eq369 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_95 : ¬ FinImplies Eq328 Eq370 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_96 : ¬ FinImplies Eq328 Eq371 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_79_97 : FinImplies Eq328 Eq374 := (atomic_328_380.toFin.trans atomic_380_374.toFin)
theorem q_79_98 : FinImplies Eq328 Eq377 := (atomic_328_380.toFin.trans atomic_380_377.toFin)
theorem q_79_99 : ¬ FinImplies Eq328 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq328 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_100 : FinImplies Eq328 Eq380 := atomic_328_380.toFin
theorem q_79_101 : ¬ FinImplies Eq328 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_102 : ¬ FinImplies Eq328 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_79_103 : ¬ FinImplies Eq328 Eq394 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq328 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)

def qRowBool_74 (cj : Fin 104) : Bool :=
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

def qRowBool_75 (cj : Fin 104) : Bool :=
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

def qRowBool_76 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_77 (cj : Fin 104) : Bool :=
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

def qRowBool_78 (cj : Fin 104) : Bool :=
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

def qRowBool_79 (cj : Fin 104) : Bool :=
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
