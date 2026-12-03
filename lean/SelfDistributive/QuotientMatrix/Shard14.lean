module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-! # Quotient Poset `104 × 104` Theorem Matrix — Shard 14 (classes 92..97, 624 theorems) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.Models SelfDistributive.AtomicEdges

@[expose] public section

theorem q_92_0 : FinImplies Eq366 Eq0 := (atomic_366_358.toFin.trans atomic_358_0.toFin)
theorem q_92_1 : ¬ FinImplies Eq366 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_2 : ¬ FinImplies Eq366 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_3 : ¬ FinImplies Eq366 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_4 : ¬ FinImplies Eq366 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_5 : ¬ FinImplies Eq366 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_6 : ¬ FinImplies Eq366 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_7 : ¬ FinImplies Eq366 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_8 : ¬ FinImplies Eq366 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_9 : ¬ FinImplies Eq366 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_10 : ¬ FinImplies Eq366 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_11 : ¬ FinImplies Eq366 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_12 : ¬ FinImplies Eq366 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_13 : ¬ FinImplies Eq366 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_14 : ¬ FinImplies Eq366 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_15 : ¬ FinImplies Eq366 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_16 : ¬ FinImplies Eq366 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_17 : ¬ FinImplies Eq366 Eq38 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq366 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_92_18 : ¬ FinImplies Eq366 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_19 : ¬ FinImplies Eq366 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_20 : ¬ FinImplies Eq366 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_21 : ¬ FinImplies Eq366 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_22 : ¬ FinImplies Eq366 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_23 : ¬ FinImplies Eq366 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_24 : ¬ FinImplies Eq366 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_25 : ¬ FinImplies Eq366 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_26 : ¬ FinImplies Eq366 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_27 : ¬ FinImplies Eq366 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_28 : ¬ FinImplies Eq366 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_29 : ¬ FinImplies Eq366 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_30 : ¬ FinImplies Eq366 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_31 : ¬ FinImplies Eq366 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_32 : ¬ FinImplies Eq366 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_33 : ¬ FinImplies Eq366 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_34 : ¬ FinImplies Eq366 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_35 : ¬ FinImplies Eq366 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_36 : ¬ FinImplies Eq366 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_37 : ¬ FinImplies Eq366 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_38 : ¬ FinImplies Eq366 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_39 : ¬ FinImplies Eq366 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_40 : ¬ FinImplies Eq366 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_41 : ¬ FinImplies Eq366 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_42 : ¬ FinImplies Eq366 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_43 : ¬ FinImplies Eq366 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_44 : ¬ FinImplies Eq366 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_45 : ¬ FinImplies Eq366 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_46 : ¬ FinImplies Eq366 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_47 : ¬ FinImplies Eq366 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_48 : ¬ FinImplies Eq366 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_49 : ¬ FinImplies Eq366 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_50 : ¬ FinImplies Eq366 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_51 : ¬ FinImplies Eq366 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_52 : ¬ FinImplies Eq366 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_53 : ¬ FinImplies Eq366 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_54 : ¬ FinImplies Eq366 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_55 : ¬ FinImplies Eq366 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_56 : ¬ FinImplies Eq366 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_57 : ¬ FinImplies Eq366 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_58 : ¬ FinImplies Eq366 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_59 : ¬ FinImplies Eq366 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_60 : ¬ FinImplies Eq366 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_61 : ¬ FinImplies Eq366 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_62 : ¬ FinImplies Eq366 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_63 : ¬ FinImplies Eq366 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_64 : ¬ FinImplies Eq366 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq366 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_65 : ¬ FinImplies Eq366 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_66 : ¬ FinImplies Eq366 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_67 : ¬ FinImplies Eq366 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_68 : ¬ FinImplies Eq366 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_69 : ¬ FinImplies Eq366 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_70 : ¬ FinImplies Eq366 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_71 : ¬ FinImplies Eq366 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_72 : ¬ FinImplies Eq366 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_73 : ¬ FinImplies Eq366 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_74 : ¬ FinImplies Eq366 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_75 : ¬ FinImplies Eq366 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_76 : ¬ FinImplies Eq366 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_77 : ¬ FinImplies Eq366 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_78 : ¬ FinImplies Eq366 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_79 : ¬ FinImplies Eq366 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_80 : ¬ FinImplies Eq366 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_81 : ¬ FinImplies Eq366 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_82 : ¬ FinImplies Eq366 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_83 : ¬ FinImplies Eq366 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_84 : FinImplies Eq366 Eq358 := atomic_366_358.toFin
theorem q_92_85 : ¬ FinImplies Eq366 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_86 : ¬ FinImplies Eq366 Eq360 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq366 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_92_87 : ¬ FinImplies Eq366 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_88 : ¬ FinImplies Eq366 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_89 : ¬ FinImplies Eq366 Eq363 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq366 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_92_90 : ¬ FinImplies Eq366 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_91 : ¬ FinImplies Eq366 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_92 : FinImplies Eq366 Eq366 := fun _ _ _ h => h
theorem q_92_93 : ¬ FinImplies Eq366 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_94 : ¬ FinImplies Eq366 Eq369 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq366 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_95 : ¬ FinImplies Eq366 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_96 : ¬ FinImplies Eq366 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_97 : ¬ FinImplies Eq366 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq366 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_98 : ¬ FinImplies Eq366 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_99 : ¬ FinImplies Eq366 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_100 : ¬ FinImplies Eq366 Eq380 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq366 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_92_101 : ¬ FinImplies Eq366 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq366 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_102 : ¬ FinImplies Eq366 Eq384 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq366 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_92_103 : ¬ FinImplies Eq366 Eq394 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq366 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_93_0 : FinImplies Eq367 Eq0 := ((atomic_367_359.toFin.trans atomic_359_358.toFin).trans atomic_358_0.toFin)
theorem q_93_1 : ¬ FinImplies Eq367 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_2 : ¬ FinImplies Eq367 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_3 : ¬ FinImplies Eq367 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_4 : ¬ FinImplies Eq367 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_5 : ¬ FinImplies Eq367 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_6 : ¬ FinImplies Eq367 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_7 : ¬ FinImplies Eq367 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_8 : ¬ FinImplies Eq367 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_9 : ¬ FinImplies Eq367 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_10 : ¬ FinImplies Eq367 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_11 : ¬ FinImplies Eq367 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_12 : ¬ FinImplies Eq367 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_13 : ¬ FinImplies Eq367 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_14 : ¬ FinImplies Eq367 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_15 : ¬ FinImplies Eq367 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_16 : ¬ FinImplies Eq367 Eq37 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_17 : ¬ FinImplies Eq367 Eq38 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_93_18 : FinImplies Eq367 Eq39 := (atomicFin_367_313.trans atomic_313_39.toFin)
theorem q_93_19 : ¬ FinImplies Eq367 Eq40 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_20 : ¬ FinImplies Eq367 Eq42 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_93_21 : ¬ FinImplies Eq367 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_22 : ¬ FinImplies Eq367 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_23 : ¬ FinImplies Eq367 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_24 : ¬ FinImplies Eq367 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_25 : ¬ FinImplies Eq367 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_26 : ¬ FinImplies Eq367 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_27 : ¬ FinImplies Eq367 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_28 : ¬ FinImplies Eq367 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_29 : ¬ FinImplies Eq367 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_30 : ¬ FinImplies Eq367 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_31 : ¬ FinImplies Eq367 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_32 : ¬ FinImplies Eq367 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_33 : ¬ FinImplies Eq367 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_34 : ¬ FinImplies Eq367 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_35 : ¬ FinImplies Eq367 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_36 : ¬ FinImplies Eq367 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_37 : ¬ FinImplies Eq367 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_38 : ¬ FinImplies Eq367 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_39 : ¬ FinImplies Eq367 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_40 : ¬ FinImplies Eq367 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_41 : ¬ FinImplies Eq367 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_42 : ¬ FinImplies Eq367 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_43 : ¬ FinImplies Eq367 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_44 : ¬ FinImplies Eq367 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_45 : ¬ FinImplies Eq367 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_46 : ¬ FinImplies Eq367 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_47 : ¬ FinImplies Eq367 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_48 : ¬ FinImplies Eq367 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_49 : ¬ FinImplies Eq367 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_50 : ¬ FinImplies Eq367 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_51 : ¬ FinImplies Eq367 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_52 : ¬ FinImplies Eq367 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_53 : ¬ FinImplies Eq367 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_54 : ¬ FinImplies Eq367 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_55 : ¬ FinImplies Eq367 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_56 : ¬ FinImplies Eq367 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_57 : ¬ FinImplies Eq367 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_58 : ¬ FinImplies Eq367 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_59 : ¬ FinImplies Eq367 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_60 : ¬ FinImplies Eq367 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_61 : ¬ FinImplies Eq367 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_62 : ¬ FinImplies Eq367 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_63 : ¬ FinImplies Eq367 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_64 : ¬ FinImplies Eq367 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq367 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_65 : FinImplies Eq367 Eq306 := ((atomic_367_359.toFin.trans atomic_359_307.toFin).trans atomic_307_306.toFin)
theorem q_93_66 : FinImplies Eq367 Eq307 := (atomic_367_359.toFin.trans atomic_359_307.toFin)
theorem q_93_67 : FinImplies Eq367 Eq308 := (((atomicFin_367_313.trans atomic_313_39.toFin).trans atomic_39_309.toFin).trans atomic_309_308.toFin)
theorem q_93_68 : FinImplies Eq367 Eq309 := ((atomicFin_367_313.trans atomic_313_39.toFin).trans atomic_39_309.toFin)
theorem q_93_69 : FinImplies Eq367 Eq310 := (atomicFin_367_313.trans atomic_313_310.toFin)
theorem q_93_70 : FinImplies Eq367 Eq311 := ((atomicFin_367_313.trans atomic_313_39.toFin).trans atomic_39_311.toFin)
theorem q_93_71 : FinImplies Eq367 Eq312 := ((atomicFin_367_313.trans atomic_313_39.toFin).trans atomic_39_312.toFin)
theorem q_93_72 : FinImplies Eq367 Eq313 := atomicFin_367_313
theorem q_93_73 : FinImplies Eq367 Eq314 := ((atomicFin_367_313.trans atomic_313_317.toFin).trans atomic_317_314.toFin)
theorem q_93_74 : FinImplies Eq367 Eq317 := (atomicFin_367_313.trans atomic_313_317.toFin)
theorem q_93_75 : ¬ FinImplies Eq367 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_76 : ¬ FinImplies Eq367 Eq324 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_77 : ¬ FinImplies Eq367 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_78 : ¬ FinImplies Eq367 Eq326 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_79 : ¬ FinImplies Eq367 Eq328 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_80 : ¬ FinImplies Eq367 Eq331 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_81 : ¬ FinImplies Eq367 Eq332 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_82 : ¬ FinImplies Eq367 Eq334 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_83 : ¬ FinImplies Eq367 Eq335 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_84 : FinImplies Eq367 Eq358 := (atomic_367_359.toFin.trans atomic_359_358.toFin)
theorem q_93_85 : FinImplies Eq367 Eq359 := atomic_367_359.toFin
theorem q_93_86 : ¬ FinImplies Eq367 Eq360 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq367 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_93_87 : ¬ FinImplies Eq367 Eq361 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_88 : ¬ FinImplies Eq367 Eq362 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_89 : ¬ FinImplies Eq367 Eq363 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_93_90 : ¬ FinImplies Eq367 Eq364 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq367 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_93_91 : ¬ FinImplies Eq367 Eq365 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_92 : FinImplies Eq367 Eq366 := atomic_367_366.toFin
theorem q_93_93 : FinImplies Eq367 Eq367 := fun _ _ _ h => h
theorem q_93_94 : ¬ FinImplies Eq367 Eq369 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_95 : ¬ FinImplies Eq367 Eq370 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq367 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_93_96 : ¬ FinImplies Eq367 Eq371 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_97 : ¬ FinImplies Eq367 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_98 : ¬ FinImplies Eq367 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq367 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_99 : ¬ FinImplies Eq367 Eq378 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_100 : ¬ FinImplies Eq367 Eq380 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_93_101 : ¬ FinImplies Eq367 Eq383 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_93_102 : ¬ FinImplies Eq367 Eq384 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_93_103 : ¬ FinImplies Eq367 Eq394 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq367 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_94_0 : FinImplies Eq369 Eq0 := ((atomic_369_360.toFin.trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_94_1 : ¬ FinImplies Eq369 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_2 : ¬ FinImplies Eq369 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_3 : ¬ FinImplies Eq369 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_4 : ¬ FinImplies Eq369 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_5 : ¬ FinImplies Eq369 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_6 : ¬ FinImplies Eq369 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_7 : ¬ FinImplies Eq369 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_8 : ¬ FinImplies Eq369 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_9 : ¬ FinImplies Eq369 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_10 : ¬ FinImplies Eq369 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_11 : ¬ FinImplies Eq369 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_12 : ¬ FinImplies Eq369 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_13 : ¬ FinImplies Eq369 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_14 : ¬ FinImplies Eq369 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_15 : ¬ FinImplies Eq369 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_16 : ¬ FinImplies Eq369 Eq37 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_17 : ¬ FinImplies Eq369 Eq38 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_18 : ¬ FinImplies Eq369 Eq39 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_19 : ¬ FinImplies Eq369 Eq40 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_20 : ¬ FinImplies Eq369 Eq42 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_21 : ¬ FinImplies Eq369 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_22 : ¬ FinImplies Eq369 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_23 : ¬ FinImplies Eq369 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_24 : ¬ FinImplies Eq369 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_25 : ¬ FinImplies Eq369 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_26 : ¬ FinImplies Eq369 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_27 : ¬ FinImplies Eq369 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_28 : ¬ FinImplies Eq369 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_29 : ¬ FinImplies Eq369 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_30 : ¬ FinImplies Eq369 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_31 : ¬ FinImplies Eq369 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_32 : ¬ FinImplies Eq369 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_33 : ¬ FinImplies Eq369 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_34 : ¬ FinImplies Eq369 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_35 : ¬ FinImplies Eq369 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_36 : ¬ FinImplies Eq369 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_37 : ¬ FinImplies Eq369 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_38 : ¬ FinImplies Eq369 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_39 : ¬ FinImplies Eq369 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_40 : ¬ FinImplies Eq369 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_41 : ¬ FinImplies Eq369 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_42 : ¬ FinImplies Eq369 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_43 : ¬ FinImplies Eq369 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_44 : ¬ FinImplies Eq369 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_45 : ¬ FinImplies Eq369 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_46 : ¬ FinImplies Eq369 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_47 : ¬ FinImplies Eq369 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_48 : ¬ FinImplies Eq369 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_49 : ¬ FinImplies Eq369 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_50 : ¬ FinImplies Eq369 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_51 : ¬ FinImplies Eq369 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_52 : ¬ FinImplies Eq369 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_53 : ¬ FinImplies Eq369 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_54 : ¬ FinImplies Eq369 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_55 : ¬ FinImplies Eq369 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_56 : ¬ FinImplies Eq369 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_57 : ¬ FinImplies Eq369 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_58 : ¬ FinImplies Eq369 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_59 : ¬ FinImplies Eq369 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_60 : ¬ FinImplies Eq369 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_61 : ¬ FinImplies Eq369 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_62 : ¬ FinImplies Eq369 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_63 : ¬ FinImplies Eq369 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_64 : ¬ FinImplies Eq369 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq369 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_65 : ¬ FinImplies Eq369 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_66 : ¬ FinImplies Eq369 Eq307 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_67 : ¬ FinImplies Eq369 Eq308 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_68 : ¬ FinImplies Eq369 Eq309 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_69 : ¬ FinImplies Eq369 Eq310 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_70 : ¬ FinImplies Eq369 Eq311 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_71 : ¬ FinImplies Eq369 Eq312 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_72 : ¬ FinImplies Eq369 Eq313 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_73 : ¬ FinImplies Eq369 Eq314 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_74 : ¬ FinImplies Eq369 Eq317 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_75 : ¬ FinImplies Eq369 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_76 : ¬ FinImplies Eq369 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_77 : ¬ FinImplies Eq369 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_78 : ¬ FinImplies Eq369 Eq326 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_79 : ¬ FinImplies Eq369 Eq328 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_80 : ¬ FinImplies Eq369 Eq331 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_81 : ¬ FinImplies Eq369 Eq332 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_82 : ¬ FinImplies Eq369 Eq334 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_83 : ¬ FinImplies Eq369 Eq335 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_84 : FinImplies Eq369 Eq358 := (atomic_369_360.toFin.trans atomic_360_358.toFin)
theorem q_94_85 : ¬ FinImplies Eq369 Eq359 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_86 : FinImplies Eq369 Eq360 := atomic_369_360.toFin
theorem q_94_87 : ¬ FinImplies Eq369 Eq361 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_88 : ¬ FinImplies Eq369 Eq362 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_89 : FinImplies Eq369 Eq363 := atomic_369_363.toFin
theorem q_94_90 : ¬ FinImplies Eq369 Eq364 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_91 : ¬ FinImplies Eq369 Eq365 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_92 : FinImplies Eq369 Eq366 := atomic_369_366.toFin
theorem q_94_93 : ¬ FinImplies Eq369 Eq367 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_94 : FinImplies Eq369 Eq369 := fun _ _ _ h => h
theorem q_94_95 : ¬ FinImplies Eq369 Eq370 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_96 : ¬ FinImplies Eq369 Eq371 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_97 : ¬ FinImplies Eq369 Eq374 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_98 : ¬ FinImplies Eq369 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_99 : ¬ FinImplies Eq369 Eq378 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_100 : ¬ FinImplies Eq369 Eq380 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_94_101 : ¬ FinImplies Eq369 Eq383 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_102 : ¬ FinImplies Eq369 Eq384 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_94_103 : ¬ FinImplies Eq369 Eq394 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq369 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_0 : FinImplies Eq370 Eq0 := ((atomic_370_360.toFin.trans atomic_360_358.toFin).trans atomic_358_0.toFin)
theorem q_95_1 : ¬ FinImplies Eq370 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_2 : ¬ FinImplies Eq370 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_3 : ¬ FinImplies Eq370 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_4 : ¬ FinImplies Eq370 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_5 : ¬ FinImplies Eq370 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_6 : ¬ FinImplies Eq370 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_7 : ¬ FinImplies Eq370 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_8 : ¬ FinImplies Eq370 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_9 : ¬ FinImplies Eq370 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_10 : ¬ FinImplies Eq370 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_11 : ¬ FinImplies Eq370 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_12 : ¬ FinImplies Eq370 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_13 : ¬ FinImplies Eq370 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_14 : ¬ FinImplies Eq370 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_15 : ¬ FinImplies Eq370 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_16 : ¬ FinImplies Eq370 Eq37 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_17 : ¬ FinImplies Eq370 Eq38 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_95_18 : FinImplies Eq370 Eq39 := ((atomic_370_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin)
theorem q_95_19 : ¬ FinImplies Eq370 Eq40 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_20 : ¬ FinImplies Eq370 Eq42 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_95_21 : ¬ FinImplies Eq370 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_22 : ¬ FinImplies Eq370 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_23 : ¬ FinImplies Eq370 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_24 : ¬ FinImplies Eq370 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_25 : ¬ FinImplies Eq370 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_26 : ¬ FinImplies Eq370 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_27 : ¬ FinImplies Eq370 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_28 : ¬ FinImplies Eq370 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_29 : ¬ FinImplies Eq370 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_30 : ¬ FinImplies Eq370 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_31 : ¬ FinImplies Eq370 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_32 : ¬ FinImplies Eq370 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_33 : ¬ FinImplies Eq370 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_34 : ¬ FinImplies Eq370 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_35 : ¬ FinImplies Eq370 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_36 : ¬ FinImplies Eq370 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_37 : ¬ FinImplies Eq370 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_38 : ¬ FinImplies Eq370 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_39 : ¬ FinImplies Eq370 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_40 : ¬ FinImplies Eq370 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_41 : ¬ FinImplies Eq370 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_42 : ¬ FinImplies Eq370 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_43 : ¬ FinImplies Eq370 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_44 : ¬ FinImplies Eq370 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_45 : ¬ FinImplies Eq370 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_46 : ¬ FinImplies Eq370 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_47 : ¬ FinImplies Eq370 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_48 : ¬ FinImplies Eq370 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_49 : ¬ FinImplies Eq370 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_50 : ¬ FinImplies Eq370 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_51 : ¬ FinImplies Eq370 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_52 : ¬ FinImplies Eq370 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_53 : ¬ FinImplies Eq370 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_54 : ¬ FinImplies Eq370 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_55 : ¬ FinImplies Eq370 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_56 : ¬ FinImplies Eq370 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_57 : ¬ FinImplies Eq370 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_58 : ¬ FinImplies Eq370 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_59 : ¬ FinImplies Eq370 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_60 : ¬ FinImplies Eq370 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_61 : ¬ FinImplies Eq370 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_62 : ¬ FinImplies Eq370 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_63 : ¬ FinImplies Eq370 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_64 : ¬ FinImplies Eq370 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq370 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_65 : FinImplies Eq370 Eq306 := ((atomic_370_364.toFin.trans atomic_364_312.toFin).trans atomic_312_306.toFin)
theorem q_95_66 : FinImplies Eq370 Eq307 := ((atomic_370_367.toFin.trans atomic_367_359.toFin).trans atomic_359_307.toFin)
theorem q_95_67 : FinImplies Eq370 Eq308 := ((((atomic_370_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin).trans atomic_39_309.toFin).trans atomic_309_308.toFin)
theorem q_95_68 : FinImplies Eq370 Eq309 := (((atomic_370_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin).trans atomic_39_309.toFin)
theorem q_95_69 : FinImplies Eq370 Eq310 := ((atomic_370_367.toFin.trans atomicFin_367_313).trans atomic_313_310.toFin)
theorem q_95_70 : FinImplies Eq370 Eq311 := (((atomic_370_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin).trans atomic_39_311.toFin)
theorem q_95_71 : FinImplies Eq370 Eq312 := (atomic_370_364.toFin.trans atomic_364_312.toFin)
theorem q_95_72 : FinImplies Eq370 Eq313 := (atomic_370_367.toFin.trans atomicFin_367_313)
theorem q_95_73 : FinImplies Eq370 Eq314 := (((atomic_370_367.toFin.trans atomicFin_367_313).trans atomic_313_317.toFin).trans atomic_317_314.toFin)
theorem q_95_74 : FinImplies Eq370 Eq317 := ((atomic_370_367.toFin.trans atomicFin_367_313).trans atomic_313_317.toFin)
theorem q_95_75 : ¬ FinImplies Eq370 Eq322 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_76 : ¬ FinImplies Eq370 Eq324 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_77 : ¬ FinImplies Eq370 Eq325 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_78 : ¬ FinImplies Eq370 Eq326 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_79 : ¬ FinImplies Eq370 Eq328 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_80 : ¬ FinImplies Eq370 Eq331 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_81 : ¬ FinImplies Eq370 Eq332 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_82 : ¬ FinImplies Eq370 Eq334 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_83 : ¬ FinImplies Eq370 Eq335 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_84 : FinImplies Eq370 Eq358 := (atomic_370_360.toFin.trans atomic_360_358.toFin)
theorem q_95_85 : FinImplies Eq370 Eq359 := (atomic_370_367.toFin.trans atomic_367_359.toFin)
theorem q_95_86 : FinImplies Eq370 Eq360 := atomic_370_360.toFin
theorem q_95_87 : ¬ FinImplies Eq370 Eq361 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_88 : ¬ FinImplies Eq370 Eq362 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_89 : ¬ FinImplies Eq370 Eq363 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_95_90 : FinImplies Eq370 Eq364 := atomic_370_364.toFin
theorem q_95_91 : ¬ FinImplies Eq370 Eq365 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_92 : FinImplies Eq370 Eq366 := (atomic_370_367.toFin.trans atomic_367_366.toFin)
theorem q_95_93 : FinImplies Eq370 Eq367 := atomic_370_367.toFin
theorem q_95_94 : ¬ FinImplies Eq370 Eq369 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_95 : FinImplies Eq370 Eq370 := fun _ _ _ h => h
theorem q_95_96 : ¬ FinImplies Eq370 Eq371 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_97 : ¬ FinImplies Eq370 Eq374 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_98 : ¬ FinImplies Eq370 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq370 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_99 : ¬ FinImplies Eq370 Eq378 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_100 : ¬ FinImplies Eq370 Eq380 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_95_101 : ¬ FinImplies Eq370 Eq383 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_95_102 : ¬ FinImplies Eq370 Eq384 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨2, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_95_103 : ¬ FinImplies Eq370 Eq394 := by
  intro h; have hb := @h 3 model11Magma model11_isShelf model11_sat_Eq370 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_96_0 : FinImplies Eq371 Eq0 := ((atomic_371_361.toFin.trans atomic_361_306.toFin).trans atomic_306_0.toFin)
theorem q_96_1 : ¬ FinImplies Eq371 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_2 : ¬ FinImplies Eq371 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_3 : ¬ FinImplies Eq371 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_4 : ¬ FinImplies Eq371 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_5 : ¬ FinImplies Eq371 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_6 : ¬ FinImplies Eq371 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_7 : ¬ FinImplies Eq371 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_8 : ¬ FinImplies Eq371 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_9 : ¬ FinImplies Eq371 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_10 : ¬ FinImplies Eq371 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_11 : ¬ FinImplies Eq371 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_12 : ¬ FinImplies Eq371 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_13 : ¬ FinImplies Eq371 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_14 : ¬ FinImplies Eq371 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_15 : ¬ FinImplies Eq371 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_16 : ¬ FinImplies Eq371 Eq37 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_17 : ¬ FinImplies Eq371 Eq38 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_18 : FinImplies Eq371 Eq39 := ((atomic_371_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin)
theorem q_96_19 : ¬ FinImplies Eq371 Eq40 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_20 : ¬ FinImplies Eq371 Eq42 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_21 : ¬ FinImplies Eq371 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_22 : ¬ FinImplies Eq371 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_23 : ¬ FinImplies Eq371 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_24 : ¬ FinImplies Eq371 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_25 : ¬ FinImplies Eq371 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_26 : ¬ FinImplies Eq371 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_27 : ¬ FinImplies Eq371 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_28 : ¬ FinImplies Eq371 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_29 : ¬ FinImplies Eq371 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_30 : ¬ FinImplies Eq371 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_31 : ¬ FinImplies Eq371 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_32 : ¬ FinImplies Eq371 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_33 : ¬ FinImplies Eq371 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_34 : ¬ FinImplies Eq371 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_35 : ¬ FinImplies Eq371 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_36 : ¬ FinImplies Eq371 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_37 : ¬ FinImplies Eq371 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_38 : ¬ FinImplies Eq371 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_39 : ¬ FinImplies Eq371 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_40 : ¬ FinImplies Eq371 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_41 : ¬ FinImplies Eq371 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_42 : ¬ FinImplies Eq371 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_43 : ¬ FinImplies Eq371 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_44 : ¬ FinImplies Eq371 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_45 : ¬ FinImplies Eq371 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_46 : ¬ FinImplies Eq371 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_47 : ¬ FinImplies Eq371 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_48 : ¬ FinImplies Eq371 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_49 : ¬ FinImplies Eq371 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_50 : ¬ FinImplies Eq371 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_51 : ¬ FinImplies Eq371 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_52 : ¬ FinImplies Eq371 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_53 : ¬ FinImplies Eq371 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_54 : ¬ FinImplies Eq371 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_55 : ¬ FinImplies Eq371 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_56 : ¬ FinImplies Eq371 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_57 : ¬ FinImplies Eq371 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_58 : ¬ FinImplies Eq371 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_59 : ¬ FinImplies Eq371 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_60 : ¬ FinImplies Eq371 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_61 : ¬ FinImplies Eq371 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_62 : ¬ FinImplies Eq371 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_63 : ¬ FinImplies Eq371 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_64 : ¬ FinImplies Eq371 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq371 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_65 : FinImplies Eq371 Eq306 := (atomic_371_361.toFin.trans atomic_361_306.toFin)
theorem q_96_66 : FinImplies Eq371 Eq307 := ((atomic_371_367.toFin.trans atomic_367_359.toFin).trans atomic_359_307.toFin)
theorem q_96_67 : FinImplies Eq371 Eq308 := ((((atomic_371_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin).trans atomic_39_309.toFin).trans atomic_309_308.toFin)
theorem q_96_68 : FinImplies Eq371 Eq309 := (((atomic_371_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin).trans atomic_39_309.toFin)
theorem q_96_69 : FinImplies Eq371 Eq310 := ((atomic_371_367.toFin.trans atomicFin_367_313).trans atomic_313_310.toFin)
theorem q_96_70 : FinImplies Eq371 Eq311 := (((atomic_371_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin).trans atomic_39_311.toFin)
theorem q_96_71 : FinImplies Eq371 Eq312 := (((atomic_371_367.toFin.trans atomicFin_367_313).trans atomic_313_39.toFin).trans atomic_39_312.toFin)
theorem q_96_72 : FinImplies Eq371 Eq313 := (atomic_371_367.toFin.trans atomicFin_367_313)
theorem q_96_73 : FinImplies Eq371 Eq314 := (((atomic_371_367.toFin.trans atomicFin_367_313).trans atomic_313_317.toFin).trans atomic_317_314.toFin)
theorem q_96_74 : FinImplies Eq371 Eq317 := ((atomic_371_367.toFin.trans atomicFin_367_313).trans atomic_313_317.toFin)
theorem q_96_75 : ¬ FinImplies Eq371 Eq322 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_76 : ¬ FinImplies Eq371 Eq324 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_77 : ¬ FinImplies Eq371 Eq325 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_78 : ¬ FinImplies Eq371 Eq326 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_79 : ¬ FinImplies Eq371 Eq328 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_80 : ¬ FinImplies Eq371 Eq331 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_81 : ¬ FinImplies Eq371 Eq332 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_82 : ¬ FinImplies Eq371 Eq334 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_83 : ¬ FinImplies Eq371 Eq335 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_84 : FinImplies Eq371 Eq358 := (atomic_371_361.toFin.trans atomic_361_358.toFin)
theorem q_96_85 : FinImplies Eq371 Eq359 := (atomic_371_367.toFin.trans atomic_367_359.toFin)
theorem q_96_86 : ¬ FinImplies Eq371 Eq360 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq371 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_96_87 : FinImplies Eq371 Eq361 := atomic_371_361.toFin
theorem q_96_88 : ¬ FinImplies Eq371 Eq362 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq371 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_89 : FinImplies Eq371 Eq363 := atomic_371_363.toFin
theorem q_96_90 : ¬ FinImplies Eq371 Eq364 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq371 ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_96_91 : ¬ FinImplies Eq371 Eq365 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_96_92 : FinImplies Eq371 Eq366 := (atomic_371_367.toFin.trans atomic_367_366.toFin)
theorem q_96_93 : FinImplies Eq371 Eq367 := atomic_371_367.toFin
theorem q_96_94 : ¬ FinImplies Eq371 Eq369 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq371 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_96_95 : ¬ FinImplies Eq371 Eq370 := by
  intro h; have hb := @h 5 model28Magma model28_isShelf model28_sat_Eq371 ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩; exact absurd hb (by decide)
theorem q_96_96 : FinImplies Eq371 Eq371 := fun _ _ _ h => h
theorem q_96_97 : ¬ FinImplies Eq371 Eq374 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_98 : ¬ FinImplies Eq371 Eq377 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_99 : ¬ FinImplies Eq371 Eq378 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_100 : ¬ FinImplies Eq371 Eq380 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_96_101 : ¬ FinImplies Eq371 Eq383 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_102 : ¬ FinImplies Eq371 Eq384 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_96_103 : ¬ FinImplies Eq371 Eq394 := by
  intro h; have hb := @h 4 model18Magma model18_isShelf model18_sat_Eq371 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_0 : FinImplies Eq374 Eq0 := (atomic_374_358.toFin.trans atomic_358_0.toFin)
theorem q_97_1 : ¬ FinImplies Eq374 Eq1 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_2 : ¬ FinImplies Eq374 Eq2 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_3 : ¬ FinImplies Eq374 Eq3 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_4 : ¬ FinImplies Eq374 Eq4 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_5 : ¬ FinImplies Eq374 Eq7 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_6 : ¬ FinImplies Eq374 Eq8 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_7 : ¬ FinImplies Eq374 Eq9 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_8 : ¬ FinImplies Eq374 Eq12 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_9 : ¬ FinImplies Eq374 Eq13 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_10 : ¬ FinImplies Eq374 Eq15 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_11 : ¬ FinImplies Eq374 Eq22 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_12 : ¬ FinImplies Eq374 Eq24 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_13 : ¬ FinImplies Eq374 Eq25 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_14 : ¬ FinImplies Eq374 Eq27 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_15 : ¬ FinImplies Eq374 Eq30 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_16 : ¬ FinImplies Eq374 Eq37 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_17 : ¬ FinImplies Eq374 Eq38 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_18 : ¬ FinImplies Eq374 Eq39 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_19 : ¬ FinImplies Eq374 Eq40 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_20 : ¬ FinImplies Eq374 Eq42 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_21 : ¬ FinImplies Eq374 Eq46 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_22 : ¬ FinImplies Eq374 Eq47 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_23 : ¬ FinImplies Eq374 Eq48 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_24 : ¬ FinImplies Eq374 Eq51 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_25 : ¬ FinImplies Eq374 Eq52 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_26 : ¬ FinImplies Eq374 Eq54 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_27 : ¬ FinImplies Eq374 Eq61 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_28 : ¬ FinImplies Eq374 Eq62 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_29 : ¬ FinImplies Eq374 Eq64 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_30 : ¬ FinImplies Eq374 Eq71 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_31 : ¬ FinImplies Eq374 Eq72 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_32 : ¬ FinImplies Eq374 Eq74 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_33 : ¬ FinImplies Eq374 Eq100 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_34 : ¬ FinImplies Eq374 Eq101 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_35 : ¬ FinImplies Eq374 Eq103 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_36 : ¬ FinImplies Eq374 Eq116 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_37 : ¬ FinImplies Eq374 Eq117 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_38 : ¬ FinImplies Eq374 Eq123 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_39 : ¬ FinImplies Eq374 Eq137 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_40 : ¬ FinImplies Eq374 Eq158 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_41 : ¬ FinImplies Eq374 Eq160 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_42 : ¬ FinImplies Eq374 Eq161 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_43 : ¬ FinImplies Eq374 Eq165 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_44 : ¬ FinImplies Eq374 Eq166 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_45 : ¬ FinImplies Eq374 Eq202 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_46 : ¬ FinImplies Eq374 Eq204 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_47 : ¬ FinImplies Eq374 Eq205 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_48 : ¬ FinImplies Eq374 Eq207 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_49 : ¬ FinImplies Eq374 Eq208 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_50 : ¬ FinImplies Eq374 Eq210 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_51 : ¬ FinImplies Eq374 Eq217 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_52 : ¬ FinImplies Eq374 Eq220 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_53 : ¬ FinImplies Eq374 Eq223 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_54 : ¬ FinImplies Eq374 Eq227 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_55 : ¬ FinImplies Eq374 Eq230 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_56 : ¬ FinImplies Eq374 Eq237 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_57 : ¬ FinImplies Eq374 Eq256 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_58 : ¬ FinImplies Eq374 Eq259 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_59 : ¬ FinImplies Eq374 Eq262 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_60 : ¬ FinImplies Eq374 Eq263 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_61 : ¬ FinImplies Eq374 Eq265 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_62 : ¬ FinImplies Eq374 Eq269 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_63 : ¬ FinImplies Eq374 Eq270 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_64 : ¬ FinImplies Eq374 Eq272 := by
  intro h; have hb := @h 2 model0Magma model0_isShelf model0_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_65 : ¬ FinImplies Eq374 Eq306 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq374 ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_66 : ¬ FinImplies Eq374 Eq307 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_67 : ¬ FinImplies Eq374 Eq308 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_68 : ¬ FinImplies Eq374 Eq309 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_69 : ¬ FinImplies Eq374 Eq310 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_70 : ¬ FinImplies Eq374 Eq311 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_71 : ¬ FinImplies Eq374 Eq312 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_72 : ¬ FinImplies Eq374 Eq313 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_73 : ¬ FinImplies Eq374 Eq314 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_74 : ¬ FinImplies Eq374 Eq317 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_75 : ¬ FinImplies Eq374 Eq322 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq374 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_76 : ¬ FinImplies Eq374 Eq324 := by
  intro h; have hb := @h 2 model4Magma model4_isShelf model4_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_77 : ¬ FinImplies Eq374 Eq325 := by
  intro h; have hb := @h 2 model5Magma model5_isShelf model5_sat_Eq374 ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_78 : ¬ FinImplies Eq374 Eq326 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_79 : ¬ FinImplies Eq374 Eq328 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_80 : ¬ FinImplies Eq374 Eq331 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_81 : ¬ FinImplies Eq374 Eq332 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_82 : ¬ FinImplies Eq374 Eq334 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_83 : ¬ FinImplies Eq374 Eq335 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_84 : FinImplies Eq374 Eq358 := atomic_374_358.toFin
theorem q_97_85 : ¬ FinImplies Eq374 Eq359 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_86 : ¬ FinImplies Eq374 Eq360 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_87 : ¬ FinImplies Eq374 Eq361 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_88 : ¬ FinImplies Eq374 Eq362 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_89 : ¬ FinImplies Eq374 Eq363 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_90 : ¬ FinImplies Eq374 Eq364 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_91 : ¬ FinImplies Eq374 Eq365 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_92 : ¬ FinImplies Eq374 Eq366 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_93 : ¬ FinImplies Eq374 Eq367 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_94 : ¬ FinImplies Eq374 Eq369 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_95 : ¬ FinImplies Eq374 Eq370 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_96 : ¬ FinImplies Eq374 Eq371 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_97 : FinImplies Eq374 Eq374 := fun _ _ _ h => h
theorem q_97_98 : ¬ FinImplies Eq374 Eq377 := by
  intro h; have hb := @h 3 model7Magma model7_isShelf model7_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_99 : ¬ FinImplies Eq374 Eq378 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_100 : ¬ FinImplies Eq374 Eq380 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)
theorem q_97_101 : ¬ FinImplies Eq374 Eq383 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_102 : ¬ FinImplies Eq374 Eq384 := by
  intro h; have hb := @h 2 model2Magma model2_isShelf model2_sat_Eq374 ⟨0, by decide⟩ ⟨1, by decide⟩; exact absurd hb (by decide)
theorem q_97_103 : ¬ FinImplies Eq374 Eq394 := by
  intro h; have hb := @h 2 model1Magma model1_isShelf model1_sat_Eq374 ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩; exact absurd hb (by decide)

def qRowBool_92 (cj : Fin 104) : Bool :=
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
                true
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

def qRowBool_93 (cj : Fin 104) : Bool :=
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
                true
              else
                true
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

def qRowBool_94 (cj : Fin 104) : Bool :=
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

def qRowBool_95 (cj : Fin 104) : Bool :=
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
              true
            else
              if cj.val < 86 then
                true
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
                true
      else
        if cj.val < 97 then
          if cj.val < 94 then
            if cj.val < 92 then
              false
            else
              if cj.val < 93 then
                true
              else
                true
          else
            if cj.val < 95 then
              false
            else
              if cj.val < 96 then
                true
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

def qRowBool_96 (cj : Fin 104) : Bool :=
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
              true
            else
              if cj.val < 86 then
                true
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
                true
          else
            if cj.val < 95 then
              false
            else
              if cj.val < 96 then
                false
              else
                true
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

def qRowBool_97 (cj : Fin 104) : Bool :=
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
