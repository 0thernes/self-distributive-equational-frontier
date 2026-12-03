module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.ClassEquiv
public import SelfDistributive.QuotientMatrix.Shard11
public import SelfDistributive.QuotientMatrix.Shard12
public import SelfDistributive.QuotientMatrix.Shard13

/-! # Quotient Poset Row Dispatchers — Block 6 (classes 78..90) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.ClassEquiv

@[expose] public section

theorem qRowComplete_78 (cj : Fin 104) :
    (qRowBool_78 cj = true → FinImplies Eq326 (EqAt (repOf cj))) ∧
    (qRowBool_78 cj = false → ¬ FinImplies Eq326 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_78_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_78_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_78_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun _ => q_78_76) (fun h => Bool.noConfusion h)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_78_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun _ => q_78_78) (fun h => Bool.noConfusion h)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_78_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_78_103)

theorem qRowComplete_79 (cj : Fin 104) :
    (qRowBool_79 cj = true → FinImplies Eq328 (EqAt (repOf cj))) ∧
    (qRowBool_79 cj = false → ¬ FinImplies Eq328 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_79_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_79_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_79_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun _ => q_79_75) (fun h => Bool.noConfusion h)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_79_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun _ => q_79_79) (fun h => Bool.noConfusion h)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_79_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_79_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_79_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_79_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun _ => q_79_100) (fun h => Bool.noConfusion h)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_79_103)

theorem qRowComplete_80 (cj : Fin 104) :
    (qRowBool_80 cj = true → FinImplies Eq331 (EqAt (repOf cj))) ∧
    (qRowBool_80 cj = false → ¬ FinImplies Eq331 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_80_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun _ => q_80_20) (fun h => Bool.noConfusion h)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_80_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_80_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun _ => q_80_80) (fun h => Bool.noConfusion h)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_80_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_80_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_80_103)

theorem qRowComplete_81 (cj : Fin 104) :
    (qRowBool_81 cj = true → FinImplies Eq332 (EqAt (repOf cj))) ∧
    (qRowBool_81 cj = false → ¬ FinImplies Eq332 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_81_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_81_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_81_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun _ => q_81_81) (fun h => Bool.noConfusion h)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_81_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_81_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun _ => q_81_102) (fun h => Bool.noConfusion h)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_81_103)

theorem qRowComplete_82 (cj : Fin 104) :
    (qRowBool_82 cj = true → FinImplies Eq334 (EqAt (repOf cj))) ∧
    (qRowBool_82 cj = false → ¬ FinImplies Eq334 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_82_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_82_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_82_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun _ => q_82_82) (fun h => Bool.noConfusion h)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_82_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_82_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_82_103)

theorem qRowComplete_83 (cj : Fin 104) :
    (qRowBool_83 cj = true → FinImplies Eq335 (EqAt (repOf cj))) ∧
    (qRowBool_83 cj = false → ¬ FinImplies Eq335 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_83_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun _ => q_83_17) (fun h => Bool.noConfusion h)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_83_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_83_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_83_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_83_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun _ => q_83_74) (fun h => Bool.noConfusion h)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun _ => q_83_75) (fun h => Bool.noConfusion h)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_83_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun _ => q_83_79) (fun h => Bool.noConfusion h)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun _ => q_83_81) (fun h => Bool.noConfusion h)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun _ => q_83_83) (fun h => Bool.noConfusion h)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_83_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_83_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_83_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_83_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun _ => q_83_94) (fun h => Bool.noConfusion h)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_83_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_83_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun _ => q_83_100) (fun h => Bool.noConfusion h)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_83_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun _ => q_83_102) (fun h => Bool.noConfusion h)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun _ => q_83_103) (fun h => Bool.noConfusion h)

theorem qRowComplete_84 (cj : Fin 104) :
    (qRowBool_84 cj = true → FinImplies Eq358 (EqAt (repOf cj))) ∧
    (qRowBool_84 cj = false → ¬ FinImplies Eq358 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_84_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_84_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_84_103)

theorem qRowComplete_85 (cj : Fin 104) :
    (qRowBool_85 cj = true → FinImplies Eq359 (EqAt (repOf cj))) ∧
    (qRowBool_85 cj = false → ¬ FinImplies Eq359 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_85_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_85_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_85_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_85_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_85_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_85_103)

theorem qRowComplete_86 (cj : Fin 104) :
    (qRowBool_86 cj = true → FinImplies Eq360 (EqAt (repOf cj))) ∧
    (qRowBool_86 cj = false → ¬ FinImplies Eq360 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_86_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_86_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_86_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_86_103)

theorem qRowComplete_87 (cj : Fin 104) :
    (qRowBool_87 cj = true → FinImplies Eq361 (EqAt (repOf cj))) ∧
    (qRowBool_87 cj = false → ¬ FinImplies Eq361 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_87_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_87_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_87_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun _ => q_87_87) (fun h => Bool.noConfusion h)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_87_103)

theorem qRowComplete_88 (cj : Fin 104) :
    (qRowBool_88 cj = true → FinImplies Eq362 (EqAt (repOf cj))) ∧
    (qRowBool_88 cj = false → ¬ FinImplies Eq362 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_88_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_88_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_88_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_88_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_88_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_88_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_88_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_88_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_88_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun _ => q_88_87) (fun h => Bool.noConfusion h)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun _ => q_88_88) (fun h => Bool.noConfusion h)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_88_103)

theorem qRowComplete_89 (cj : Fin 104) :
    (qRowBool_89 cj = true → FinImplies Eq363 (EqAt (repOf cj))) ∧
    (qRowBool_89 cj = false → ¬ FinImplies Eq363 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_89_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_89_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_89_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_89_103)

theorem qRowComplete_90 (cj : Fin 104) :
    (qRowBool_90 cj = true → FinImplies Eq364 (EqAt (repOf cj))) ∧
    (qRowBool_90 cj = false → ¬ FinImplies Eq364 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_90_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_90_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_90_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_90_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun _ => q_90_90) (fun h => Bool.noConfusion h)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_90_103)

end

end SelfDistributive.QuotientMatrix
