module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.ClassEquiv
public import SelfDistributive.QuotientMatrix.Dispatch0
public import SelfDistributive.QuotientMatrix.Dispatch1
public import SelfDistributive.QuotientMatrix.Dispatch2
public import SelfDistributive.QuotientMatrix.Dispatch3
public import SelfDistributive.QuotientMatrix.Dispatch4
public import SelfDistributive.QuotientMatrix.Dispatch5
public import SelfDistributive.QuotientMatrix.Dispatch6
public import SelfDistributive.QuotientMatrix.Dispatch7

/-!
# Master `410 × 410 = 168,100`-Pair Finite-Shelf Completeness Theorem (`SelfDistributive.CompleteAtlas`)

Combines the `410` class-collapse biconditionals (`ClassEquiv`), all `855` atomic
edge proofs (`AtomicEdges`), all `36` irreducible finite shelf countermodels (`Models`),
and all `10,816` quotient-poset theorems (`QuotientMatrix`) into a single unified
decision theorem resolving 100.000% of all `168,100` finite-shelf chiral order-<=3
left self-distributive implication pairs (`69,069` TRUE, `99,031` FALSE, `0` OPEN).
-/

namespace SelfDistributive.CompleteAtlas

open SelfDistributive SelfDistributive.Equations SelfDistributive.ClassEquiv SelfDistributive.QuotientMatrix

@[expose] public section

/-- Exact quotient-poset decision table on `Fin 104 × Fin 104`. -/
def quotientFinTable (ci cj : Fin 104) : Bool :=
  if ci.val < 52 then
    if ci.val < 26 then
      if ci.val < 13 then
        if ci.val < 6 then
          if ci.val < 3 then
            if ci.val < 1 then
              qRowBool_0 cj
            else
              if ci.val < 2 then
                qRowBool_1 cj
              else
                qRowBool_2 cj
          else
            if ci.val < 4 then
              qRowBool_3 cj
            else
              if ci.val < 5 then
                qRowBool_4 cj
              else
                qRowBool_5 cj
        else
          if ci.val < 9 then
            if ci.val < 7 then
              qRowBool_6 cj
            else
              if ci.val < 8 then
                qRowBool_7 cj
              else
                qRowBool_8 cj
          else
            if ci.val < 11 then
              if ci.val < 10 then
                qRowBool_9 cj
              else
                qRowBool_10 cj
            else
              if ci.val < 12 then
                qRowBool_11 cj
              else
                qRowBool_12 cj
      else
        if ci.val < 19 then
          if ci.val < 16 then
            if ci.val < 14 then
              qRowBool_13 cj
            else
              if ci.val < 15 then
                qRowBool_14 cj
              else
                qRowBool_15 cj
          else
            if ci.val < 17 then
              qRowBool_16 cj
            else
              if ci.val < 18 then
                qRowBool_17 cj
              else
                qRowBool_18 cj
        else
          if ci.val < 22 then
            if ci.val < 20 then
              qRowBool_19 cj
            else
              if ci.val < 21 then
                qRowBool_20 cj
              else
                qRowBool_21 cj
          else
            if ci.val < 24 then
              if ci.val < 23 then
                qRowBool_22 cj
              else
                qRowBool_23 cj
            else
              if ci.val < 25 then
                qRowBool_24 cj
              else
                qRowBool_25 cj
    else
      if ci.val < 39 then
        if ci.val < 32 then
          if ci.val < 29 then
            if ci.val < 27 then
              qRowBool_26 cj
            else
              if ci.val < 28 then
                qRowBool_27 cj
              else
                qRowBool_28 cj
          else
            if ci.val < 30 then
              qRowBool_29 cj
            else
              if ci.val < 31 then
                qRowBool_30 cj
              else
                qRowBool_31 cj
        else
          if ci.val < 35 then
            if ci.val < 33 then
              qRowBool_32 cj
            else
              if ci.val < 34 then
                qRowBool_33 cj
              else
                qRowBool_34 cj
          else
            if ci.val < 37 then
              if ci.val < 36 then
                qRowBool_35 cj
              else
                qRowBool_36 cj
            else
              if ci.val < 38 then
                qRowBool_37 cj
              else
                qRowBool_38 cj
      else
        if ci.val < 45 then
          if ci.val < 42 then
            if ci.val < 40 then
              qRowBool_39 cj
            else
              if ci.val < 41 then
                qRowBool_40 cj
              else
                qRowBool_41 cj
          else
            if ci.val < 43 then
              qRowBool_42 cj
            else
              if ci.val < 44 then
                qRowBool_43 cj
              else
                qRowBool_44 cj
        else
          if ci.val < 48 then
            if ci.val < 46 then
              qRowBool_45 cj
            else
              if ci.val < 47 then
                qRowBool_46 cj
              else
                qRowBool_47 cj
          else
            if ci.val < 50 then
              if ci.val < 49 then
                qRowBool_48 cj
              else
                qRowBool_49 cj
            else
              if ci.val < 51 then
                qRowBool_50 cj
              else
                qRowBool_51 cj
  else
    if ci.val < 78 then
      if ci.val < 65 then
        if ci.val < 58 then
          if ci.val < 55 then
            if ci.val < 53 then
              qRowBool_52 cj
            else
              if ci.val < 54 then
                qRowBool_53 cj
              else
                qRowBool_54 cj
          else
            if ci.val < 56 then
              qRowBool_55 cj
            else
              if ci.val < 57 then
                qRowBool_56 cj
              else
                qRowBool_57 cj
        else
          if ci.val < 61 then
            if ci.val < 59 then
              qRowBool_58 cj
            else
              if ci.val < 60 then
                qRowBool_59 cj
              else
                qRowBool_60 cj
          else
            if ci.val < 63 then
              if ci.val < 62 then
                qRowBool_61 cj
              else
                qRowBool_62 cj
            else
              if ci.val < 64 then
                qRowBool_63 cj
              else
                qRowBool_64 cj
      else
        if ci.val < 71 then
          if ci.val < 68 then
            if ci.val < 66 then
              qRowBool_65 cj
            else
              if ci.val < 67 then
                qRowBool_66 cj
              else
                qRowBool_67 cj
          else
            if ci.val < 69 then
              qRowBool_68 cj
            else
              if ci.val < 70 then
                qRowBool_69 cj
              else
                qRowBool_70 cj
        else
          if ci.val < 74 then
            if ci.val < 72 then
              qRowBool_71 cj
            else
              if ci.val < 73 then
                qRowBool_72 cj
              else
                qRowBool_73 cj
          else
            if ci.val < 76 then
              if ci.val < 75 then
                qRowBool_74 cj
              else
                qRowBool_75 cj
            else
              if ci.val < 77 then
                qRowBool_76 cj
              else
                qRowBool_77 cj
    else
      if ci.val < 91 then
        if ci.val < 84 then
          if ci.val < 81 then
            if ci.val < 79 then
              qRowBool_78 cj
            else
              if ci.val < 80 then
                qRowBool_79 cj
              else
                qRowBool_80 cj
          else
            if ci.val < 82 then
              qRowBool_81 cj
            else
              if ci.val < 83 then
                qRowBool_82 cj
              else
                qRowBool_83 cj
        else
          if ci.val < 87 then
            if ci.val < 85 then
              qRowBool_84 cj
            else
              if ci.val < 86 then
                qRowBool_85 cj
              else
                qRowBool_86 cj
          else
            if ci.val < 89 then
              if ci.val < 88 then
                qRowBool_87 cj
              else
                qRowBool_88 cj
            else
              if ci.val < 90 then
                qRowBool_89 cj
              else
                qRowBool_90 cj
      else
        if ci.val < 97 then
          if ci.val < 94 then
            if ci.val < 92 then
              qRowBool_91 cj
            else
              if ci.val < 93 then
                qRowBool_92 cj
              else
                qRowBool_93 cj
          else
            if ci.val < 95 then
              qRowBool_94 cj
            else
              if ci.val < 96 then
                qRowBool_95 cj
              else
                qRowBool_96 cj
        else
          if ci.val < 100 then
            if ci.val < 98 then
              qRowBool_97 cj
            else
              if ci.val < 99 then
                qRowBool_98 cj
              else
                qRowBool_99 cj
          else
            if ci.val < 102 then
              if ci.val < 101 then
                qRowBool_100 cj
              else
                qRowBool_101 cj
            else
              if ci.val < 103 then
                qRowBool_102 cj
              else
                qRowBool_103 cj

/-- Exact `410 × 410` finite-shelf implication decision table. -/
def atlasFinTable (i j : Fin 410) : Bool :=
  quotientFinTable (classOf i) (classOf j)

/-- Complete `104 × 104` quotient-poset soundness & refutation completeness theorem. -/
theorem quotient_104x104_finite_complete (ci cj : Fin 104) :
    (quotientFinTable ci cj = true → FinImplies (EqAt (repOf ci)) (EqAt (repOf cj))) ∧
    (quotientFinTable ci cj = false → ¬ FinImplies (EqAt (repOf ci)) (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ ci.val := Nat.zero_le _
  have hhi0 : ci.val < 104 := ci.isLt
  if h_0_52 : ci.val < 52 then
    if h_0_26 : ci.val < 26 then
      if h_0_13 : ci.val < 13 then
        if h_0_6 : ci.val < 6 then
          if h_0_3 : ci.val < 3 then
            if h_0_1 : ci.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : ci = ⟨0, by decide⟩)]; exact qRowComplete_0 cj
            else
              have h_0_1ge : 1 ≤ ci.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : ci.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : ci = ⟨1, by decide⟩)]; exact qRowComplete_1 cj
              else
                have h_1_2ge : 2 ≤ ci.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : ci = ⟨2, by decide⟩)]; exact qRowComplete_2 cj
          else
            have h_0_3ge : 3 ≤ ci.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : ci.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : ci = ⟨3, by decide⟩)]; exact qRowComplete_3 cj
            else
              have h_3_4ge : 4 ≤ ci.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : ci.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : ci = ⟨4, by decide⟩)]; exact qRowComplete_4 cj
              else
                have h_4_5ge : 5 ≤ ci.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : ci = ⟨5, by decide⟩)]; exact qRowComplete_5 cj
        else
          have h_0_6ge : 6 ≤ ci.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : ci.val < 9 then
            if h_6_7 : ci.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : ci = ⟨6, by decide⟩)]; exact qRowComplete_6 cj
            else
              have h_6_7ge : 7 ≤ ci.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : ci.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : ci = ⟨7, by decide⟩)]; exact qRowComplete_7 cj
              else
                have h_7_8ge : 8 ≤ ci.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : ci = ⟨8, by decide⟩)]; exact qRowComplete_8 cj
          else
            have h_6_9ge : 9 ≤ ci.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : ci.val < 11 then
              if h_9_10 : ci.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : ci = ⟨9, by decide⟩)]; exact qRowComplete_9 cj
              else
                have h_9_10ge : 10 ≤ ci.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : ci = ⟨10, by decide⟩)]; exact qRowComplete_10 cj
            else
              have h_9_11ge : 11 ≤ ci.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : ci.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : ci = ⟨11, by decide⟩)]; exact qRowComplete_11 cj
              else
                have h_11_12ge : 12 ≤ ci.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : ci = ⟨12, by decide⟩)]; exact qRowComplete_12 cj
      else
        have h_0_13ge : 13 ≤ ci.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : ci.val < 19 then
          if h_13_16 : ci.val < 16 then
            if h_13_14 : ci.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : ci = ⟨13, by decide⟩)]; exact qRowComplete_13 cj
            else
              have h_13_14ge : 14 ≤ ci.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : ci.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : ci = ⟨14, by decide⟩)]; exact qRowComplete_14 cj
              else
                have h_14_15ge : 15 ≤ ci.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : ci = ⟨15, by decide⟩)]; exact qRowComplete_15 cj
          else
            have h_13_16ge : 16 ≤ ci.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : ci.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : ci = ⟨16, by decide⟩)]; exact qRowComplete_16 cj
            else
              have h_16_17ge : 17 ≤ ci.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : ci.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : ci = ⟨17, by decide⟩)]; exact qRowComplete_17 cj
              else
                have h_17_18ge : 18 ≤ ci.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : ci = ⟨18, by decide⟩)]; exact qRowComplete_18 cj
        else
          have h_13_19ge : 19 ≤ ci.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : ci.val < 22 then
            if h_19_20 : ci.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : ci = ⟨19, by decide⟩)]; exact qRowComplete_19 cj
            else
              have h_19_20ge : 20 ≤ ci.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : ci.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : ci = ⟨20, by decide⟩)]; exact qRowComplete_20 cj
              else
                have h_20_21ge : 21 ≤ ci.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : ci = ⟨21, by decide⟩)]; exact qRowComplete_21 cj
          else
            have h_19_22ge : 22 ≤ ci.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : ci.val < 24 then
              if h_22_23 : ci.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : ci = ⟨22, by decide⟩)]; exact qRowComplete_22 cj
              else
                have h_22_23ge : 23 ≤ ci.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : ci = ⟨23, by decide⟩)]; exact qRowComplete_23 cj
            else
              have h_22_24ge : 24 ≤ ci.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : ci.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : ci = ⟨24, by decide⟩)]; exact qRowComplete_24 cj
              else
                have h_24_25ge : 25 ≤ ci.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : ci = ⟨25, by decide⟩)]; exact qRowComplete_25 cj
    else
      have h_0_26ge : 26 ≤ ci.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : ci.val < 39 then
        if h_26_32 : ci.val < 32 then
          if h_26_29 : ci.val < 29 then
            if h_26_27 : ci.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : ci = ⟨26, by decide⟩)]; exact qRowComplete_26 cj
            else
              have h_26_27ge : 27 ≤ ci.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : ci.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : ci = ⟨27, by decide⟩)]; exact qRowComplete_27 cj
              else
                have h_27_28ge : 28 ≤ ci.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : ci = ⟨28, by decide⟩)]; exact qRowComplete_28 cj
          else
            have h_26_29ge : 29 ≤ ci.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : ci.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : ci = ⟨29, by decide⟩)]; exact qRowComplete_29 cj
            else
              have h_29_30ge : 30 ≤ ci.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : ci.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : ci = ⟨30, by decide⟩)]; exact qRowComplete_30 cj
              else
                have h_30_31ge : 31 ≤ ci.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : ci = ⟨31, by decide⟩)]; exact qRowComplete_31 cj
        else
          have h_26_32ge : 32 ≤ ci.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : ci.val < 35 then
            if h_32_33 : ci.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : ci = ⟨32, by decide⟩)]; exact qRowComplete_32 cj
            else
              have h_32_33ge : 33 ≤ ci.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : ci.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : ci = ⟨33, by decide⟩)]; exact qRowComplete_33 cj
              else
                have h_33_34ge : 34 ≤ ci.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : ci = ⟨34, by decide⟩)]; exact qRowComplete_34 cj
          else
            have h_32_35ge : 35 ≤ ci.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : ci.val < 37 then
              if h_35_36 : ci.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : ci = ⟨35, by decide⟩)]; exact qRowComplete_35 cj
              else
                have h_35_36ge : 36 ≤ ci.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : ci = ⟨36, by decide⟩)]; exact qRowComplete_36 cj
            else
              have h_35_37ge : 37 ≤ ci.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : ci.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : ci = ⟨37, by decide⟩)]; exact qRowComplete_37 cj
              else
                have h_37_38ge : 38 ≤ ci.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : ci = ⟨38, by decide⟩)]; exact qRowComplete_38 cj
      else
        have h_26_39ge : 39 ≤ ci.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : ci.val < 45 then
          if h_39_42 : ci.val < 42 then
            if h_39_40 : ci.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : ci = ⟨39, by decide⟩)]; exact qRowComplete_39 cj
            else
              have h_39_40ge : 40 ≤ ci.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : ci.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : ci = ⟨40, by decide⟩)]; exact qRowComplete_40 cj
              else
                have h_40_41ge : 41 ≤ ci.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : ci = ⟨41, by decide⟩)]; exact qRowComplete_41 cj
          else
            have h_39_42ge : 42 ≤ ci.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : ci.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : ci = ⟨42, by decide⟩)]; exact qRowComplete_42 cj
            else
              have h_42_43ge : 43 ≤ ci.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : ci.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : ci = ⟨43, by decide⟩)]; exact qRowComplete_43 cj
              else
                have h_43_44ge : 44 ≤ ci.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : ci = ⟨44, by decide⟩)]; exact qRowComplete_44 cj
        else
          have h_39_45ge : 45 ≤ ci.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : ci.val < 48 then
            if h_45_46 : ci.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : ci = ⟨45, by decide⟩)]; exact qRowComplete_45 cj
            else
              have h_45_46ge : 46 ≤ ci.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : ci.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : ci = ⟨46, by decide⟩)]; exact qRowComplete_46 cj
              else
                have h_46_47ge : 47 ≤ ci.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : ci = ⟨47, by decide⟩)]; exact qRowComplete_47 cj
          else
            have h_45_48ge : 48 ≤ ci.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : ci.val < 50 then
              if h_48_49 : ci.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : ci = ⟨48, by decide⟩)]; exact qRowComplete_48 cj
              else
                have h_48_49ge : 49 ≤ ci.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : ci = ⟨49, by decide⟩)]; exact qRowComplete_49 cj
            else
              have h_48_50ge : 50 ≤ ci.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : ci.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : ci = ⟨50, by decide⟩)]; exact qRowComplete_50 cj
              else
                have h_50_51ge : 51 ≤ ci.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : ci = ⟨51, by decide⟩)]; exact qRowComplete_51 cj
  else
    have h_0_52ge : 52 ≤ ci.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : ci.val < 78 then
      if h_52_65 : ci.val < 65 then
        if h_52_58 : ci.val < 58 then
          if h_52_55 : ci.val < 55 then
            if h_52_53 : ci.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : ci = ⟨52, by decide⟩)]; exact qRowComplete_52 cj
            else
              have h_52_53ge : 53 ≤ ci.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : ci.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : ci = ⟨53, by decide⟩)]; exact qRowComplete_53 cj
              else
                have h_53_54ge : 54 ≤ ci.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : ci = ⟨54, by decide⟩)]; exact qRowComplete_54 cj
          else
            have h_52_55ge : 55 ≤ ci.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : ci.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : ci = ⟨55, by decide⟩)]; exact qRowComplete_55 cj
            else
              have h_55_56ge : 56 ≤ ci.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : ci.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : ci = ⟨56, by decide⟩)]; exact qRowComplete_56 cj
              else
                have h_56_57ge : 57 ≤ ci.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : ci = ⟨57, by decide⟩)]; exact qRowComplete_57 cj
        else
          have h_52_58ge : 58 ≤ ci.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : ci.val < 61 then
            if h_58_59 : ci.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : ci = ⟨58, by decide⟩)]; exact qRowComplete_58 cj
            else
              have h_58_59ge : 59 ≤ ci.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : ci.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : ci = ⟨59, by decide⟩)]; exact qRowComplete_59 cj
              else
                have h_59_60ge : 60 ≤ ci.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : ci = ⟨60, by decide⟩)]; exact qRowComplete_60 cj
          else
            have h_58_61ge : 61 ≤ ci.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : ci.val < 63 then
              if h_61_62 : ci.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : ci = ⟨61, by decide⟩)]; exact qRowComplete_61 cj
              else
                have h_61_62ge : 62 ≤ ci.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : ci = ⟨62, by decide⟩)]; exact qRowComplete_62 cj
            else
              have h_61_63ge : 63 ≤ ci.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : ci.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : ci = ⟨63, by decide⟩)]; exact qRowComplete_63 cj
              else
                have h_63_64ge : 64 ≤ ci.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : ci = ⟨64, by decide⟩)]; exact qRowComplete_64 cj
      else
        have h_52_65ge : 65 ≤ ci.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : ci.val < 71 then
          if h_65_68 : ci.val < 68 then
            if h_65_66 : ci.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : ci = ⟨65, by decide⟩)]; exact qRowComplete_65 cj
            else
              have h_65_66ge : 66 ≤ ci.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : ci.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : ci = ⟨66, by decide⟩)]; exact qRowComplete_66 cj
              else
                have h_66_67ge : 67 ≤ ci.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : ci = ⟨67, by decide⟩)]; exact qRowComplete_67 cj
          else
            have h_65_68ge : 68 ≤ ci.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : ci.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : ci = ⟨68, by decide⟩)]; exact qRowComplete_68 cj
            else
              have h_68_69ge : 69 ≤ ci.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : ci.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : ci = ⟨69, by decide⟩)]; exact qRowComplete_69 cj
              else
                have h_69_70ge : 70 ≤ ci.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : ci = ⟨70, by decide⟩)]; exact qRowComplete_70 cj
        else
          have h_65_71ge : 71 ≤ ci.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : ci.val < 74 then
            if h_71_72 : ci.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : ci = ⟨71, by decide⟩)]; exact qRowComplete_71 cj
            else
              have h_71_72ge : 72 ≤ ci.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : ci.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : ci = ⟨72, by decide⟩)]; exact qRowComplete_72 cj
              else
                have h_72_73ge : 73 ≤ ci.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : ci = ⟨73, by decide⟩)]; exact qRowComplete_73 cj
          else
            have h_71_74ge : 74 ≤ ci.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : ci.val < 76 then
              if h_74_75 : ci.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : ci = ⟨74, by decide⟩)]; exact qRowComplete_74 cj
              else
                have h_74_75ge : 75 ≤ ci.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : ci = ⟨75, by decide⟩)]; exact qRowComplete_75 cj
            else
              have h_74_76ge : 76 ≤ ci.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : ci.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : ci = ⟨76, by decide⟩)]; exact qRowComplete_76 cj
              else
                have h_76_77ge : 77 ≤ ci.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : ci = ⟨77, by decide⟩)]; exact qRowComplete_77 cj
    else
      have h_52_78ge : 78 ≤ ci.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : ci.val < 91 then
        if h_78_84 : ci.val < 84 then
          if h_78_81 : ci.val < 81 then
            if h_78_79 : ci.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : ci = ⟨78, by decide⟩)]; exact qRowComplete_78 cj
            else
              have h_78_79ge : 79 ≤ ci.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : ci.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : ci = ⟨79, by decide⟩)]; exact qRowComplete_79 cj
              else
                have h_79_80ge : 80 ≤ ci.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : ci = ⟨80, by decide⟩)]; exact qRowComplete_80 cj
          else
            have h_78_81ge : 81 ≤ ci.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : ci.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : ci = ⟨81, by decide⟩)]; exact qRowComplete_81 cj
            else
              have h_81_82ge : 82 ≤ ci.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : ci.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : ci = ⟨82, by decide⟩)]; exact qRowComplete_82 cj
              else
                have h_82_83ge : 83 ≤ ci.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : ci = ⟨83, by decide⟩)]; exact qRowComplete_83 cj
        else
          have h_78_84ge : 84 ≤ ci.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : ci.val < 87 then
            if h_84_85 : ci.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : ci = ⟨84, by decide⟩)]; exact qRowComplete_84 cj
            else
              have h_84_85ge : 85 ≤ ci.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : ci.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : ci = ⟨85, by decide⟩)]; exact qRowComplete_85 cj
              else
                have h_85_86ge : 86 ≤ ci.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : ci = ⟨86, by decide⟩)]; exact qRowComplete_86 cj
          else
            have h_84_87ge : 87 ≤ ci.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : ci.val < 89 then
              if h_87_88 : ci.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : ci = ⟨87, by decide⟩)]; exact qRowComplete_87 cj
              else
                have h_87_88ge : 88 ≤ ci.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : ci = ⟨88, by decide⟩)]; exact qRowComplete_88 cj
            else
              have h_87_89ge : 89 ≤ ci.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : ci.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : ci = ⟨89, by decide⟩)]; exact qRowComplete_89 cj
              else
                have h_89_90ge : 90 ≤ ci.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : ci = ⟨90, by decide⟩)]; exact qRowComplete_90 cj
      else
        have h_78_91ge : 91 ≤ ci.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : ci.val < 97 then
          if h_91_94 : ci.val < 94 then
            if h_91_92 : ci.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : ci = ⟨91, by decide⟩)]; exact qRowComplete_91 cj
            else
              have h_91_92ge : 92 ≤ ci.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : ci.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : ci = ⟨92, by decide⟩)]; exact qRowComplete_92 cj
              else
                have h_92_93ge : 93 ≤ ci.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : ci = ⟨93, by decide⟩)]; exact qRowComplete_93 cj
          else
            have h_91_94ge : 94 ≤ ci.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : ci.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : ci = ⟨94, by decide⟩)]; exact qRowComplete_94 cj
            else
              have h_94_95ge : 95 ≤ ci.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : ci.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : ci = ⟨95, by decide⟩)]; exact qRowComplete_95 cj
              else
                have h_95_96ge : 96 ≤ ci.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : ci = ⟨96, by decide⟩)]; exact qRowComplete_96 cj
        else
          have h_91_97ge : 97 ≤ ci.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : ci.val < 100 then
            if h_97_98 : ci.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : ci = ⟨97, by decide⟩)]; exact qRowComplete_97 cj
            else
              have h_97_98ge : 98 ≤ ci.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : ci.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : ci = ⟨98, by decide⟩)]; exact qRowComplete_98 cj
              else
                have h_98_99ge : 99 ≤ ci.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : ci = ⟨99, by decide⟩)]; exact qRowComplete_99 cj
          else
            have h_97_100ge : 100 ≤ ci.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : ci.val < 102 then
              if h_100_101 : ci.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : ci = ⟨100, by decide⟩)]; exact qRowComplete_100 cj
              else
                have h_100_101ge : 101 ≤ ci.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : ci = ⟨101, by decide⟩)]; exact qRowComplete_101 cj
            else
              have h_100_102ge : 102 ≤ ci.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : ci.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : ci = ⟨102, by decide⟩)]; exact qRowComplete_102 cj
              else
                have h_102_103ge : 103 ≤ ci.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : ci = ⟨103, by decide⟩)]; exact qRowComplete_103 cj

/-- **Master Theorem (`410 × 410 = 168,100` Finite-Shelf Completeness):**
For EVERY pair `(i, j) : Fin 410 × Fin 410` of canonical chiral order-<=3 binary
magma equations, `atlasFinTable i j = true` implies `FinImplies (EqAt i) (EqAt j)`
and `atlasFinTable i j = false` implies `¬ FinImplies (EqAt i) (EqAt j)`. -/
theorem master_410x410_finite_complete (i j : Fin 410) :
    (atlasFinTable i j = true → FinImplies (EqAt i) (EqAt j)) ∧
    (atlasFinTable i j = false → ¬ FinImplies (EqAt i) (EqAt j)) := by
  have hq := quotient_104x104_finite_complete (classOf i) (classOf j)
  have hi := eqAt_finEquiv_rep i
  have hj := eqAt_finEquiv_rep j
  refine ⟨fun ht => ?_, fun hf hImp => ?_⟩
  · exact (hi.1.trans (hq.1 ht)).trans hj.2
  · exact hq.2 hf ((hi.2.trans hImp).trans hj.1)

/-- Fuel-bounded structural `O(log n)` divide-and-conquer finite sum (zero WF overhead). -/
def sumRangeAux : Nat → (Nat → Nat) → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, f, lo, len =>
    if len == 0 then 0
    else if len == 1 then f lo
    else
      let half := len / 2
      sumRangeAux fuel f lo half + sumRangeAux fuel f (lo + half) (len - half)

/-- Exact cardinality of each of the `104` finite equivalence classes. -/
def classSize (c : Fin 104) : Nat :=
  if c.val < 52 then
    if c.val < 26 then
      if c.val < 13 then
        if c.val < 6 then
          if c.val < 3 then
            if c.val < 1 then
              1
            else
              if c.val < 2 then
                135
              else
                2
          else
            if c.val < 4 then
              37
            else
              if c.val < 5 then
                10
              else
                3
        else
          if c.val < 9 then
            if c.val < 7 then
              6
            else
              if c.val < 8 then
                5
              else
                15
          else
            if c.val < 11 then
              if c.val < 10 then
                8
              else
                3
            else
              if c.val < 12 then
                1
              else
                2
      else
        if c.val < 19 then
          if c.val < 16 then
            if c.val < 14 then
              4
            else
              if c.val < 15 then
                3
              else
                3
          else
            if c.val < 17 then
              12
            else
              if c.val < 18 then
                7
              else
                4
        else
          if c.val < 22 then
            if c.val < 20 then
              39
            else
              if c.val < 21 then
                1
              else
                1
          else
            if c.val < 24 then
              if c.val < 23 then
                1
              else
                1
            else
              if c.val < 25 then
                2
              else
                2
    else
      if c.val < 39 then
        if c.val < 32 then
          if c.val < 29 then
            if c.val < 27 then
              1
            else
              if c.val < 28 then
                7
              else
                1
          else
            if c.val < 30 then
              1
            else
              if c.val < 31 then
                1
              else
                3
        else
          if c.val < 35 then
            if c.val < 33 then
              1
            else
              if c.val < 34 then
                1
              else
                1
          else
            if c.val < 37 then
              if c.val < 36 then
                1
              else
                1
            else
              if c.val < 38 then
                3
              else
                1
      else
        if c.val < 45 then
          if c.val < 42 then
            if c.val < 40 then
              2
            else
              if c.val < 41 then
                1
              else
                2
          else
            if c.val < 43 then
              1
            else
              if c.val < 44 then
                1
              else
                1
        else
          if c.val < 48 then
            if c.val < 46 then
              1
            else
              if c.val < 47 then
                1
              else
                1
          else
            if c.val < 50 then
              if c.val < 49 then
                1
              else
                2
            else
              if c.val < 51 then
                1
              else
                1
  else
    if c.val < 78 then
      if c.val < 65 then
        if c.val < 58 then
          if c.val < 55 then
            if c.val < 53 then
              1
            else
              if c.val < 54 then
                1
              else
                1
          else
            if c.val < 56 then
              1
            else
              if c.val < 57 then
                1
              else
                1
        else
          if c.val < 61 then
            if c.val < 59 then
              1
            else
              if c.val < 60 then
                1
              else
                1
          else
            if c.val < 63 then
              if c.val < 62 then
                1
              else
                1
            else
              if c.val < 64 then
                1
              else
                1
      else
        if c.val < 71 then
          if c.val < 68 then
            if c.val < 66 then
              1
            else
              if c.val < 67 then
                1
              else
                1
          else
            if c.val < 69 then
              1
            else
              if c.val < 70 then
                1
              else
                1
        else
          if c.val < 74 then
            if c.val < 72 then
              1
            else
              if c.val < 73 then
                3
              else
                1
          else
            if c.val < 76 then
              if c.val < 75 then
                1
              else
                1
            else
              if c.val < 77 then
                2
              else
                1
    else
      if c.val < 91 then
        if c.val < 84 then
          if c.val < 81 then
            if c.val < 79 then
              1
            else
              if c.val < 80 then
                1
              else
                2
          else
            if c.val < 82 then
              1
            else
              if c.val < 83 then
                1
              else
                6
        else
          if c.val < 87 then
            if c.val < 85 then
              1
            else
              if c.val < 86 then
                1
              else
                1
          else
            if c.val < 89 then
              if c.val < 88 then
                1
              else
                1
            else
              if c.val < 90 then
                1
              else
                1
      else
        if c.val < 97 then
          if c.val < 94 then
            if c.val < 92 then
              2
            else
              if c.val < 93 then
                1
              else
                2
          else
            if c.val < 95 then
              1
            else
              if c.val < 96 then
                1
              else
                1
        else
          if c.val < 100 then
            if c.val < 98 then
              1
            else
              if c.val < 99 then
                1
              else
                1
          else
            if c.val < 102 then
              if c.val < 101 then
                1
              else
                1
            else
              if c.val < 103 then
                1
              else
                1

/-- Kernel-checked proof that `classSize c` equals the exact count of `i : Fin 410` with `classOf i = c`. -/
def countClassMembers (c : Fin 104) : Nat :=
  sumRangeAux 10 (fun i => if h : i < 410 then if classOf ⟨i, h⟩ = c then 1 else 0 else 0) 0 410

theorem classSize_eq_countClassMembers :
    (List.finRange 104).all (fun c => classSize c == countClassMembers c) = true := by
  decide

/-- Exact count of TRUE finite-shelf pairs across all `410 × 410 = 168,100` pairs. -/
def countTrueFinitePairs : Nat :=
  sumRangeAux 8 (fun ci =>
    if hci : ci < 104 then
      classSize ⟨ci, hci⟩ *
        sumRangeAux 8 (fun cj =>
          if hcj : cj < 104 then
            if quotientFinTable ⟨ci, hci⟩ ⟨cj, hcj⟩ then classSize ⟨cj, hcj⟩ else 0
          else 0) 0 104
    else 0) 0 104

theorem atlas_exact_pair_counts :
    countTrueFinitePairs = 69069 ∧ 410 * 410 - countTrueFinitePairs = 99031 := by
  decide

end

end SelfDistributive.CompleteAtlas
