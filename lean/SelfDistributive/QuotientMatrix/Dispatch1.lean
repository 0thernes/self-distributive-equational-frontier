module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.ClassEquiv
public import SelfDistributive.QuotientMatrix.Shard01
public import SelfDistributive.QuotientMatrix.Shard02
public import SelfDistributive.QuotientMatrix.Shard03

/-! # Quotient Poset Row Dispatchers — Block 1 (classes 13..25) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.ClassEquiv

@[expose] public section

theorem qRowComplete_13 (cj : Fin 104) :
    (qRowBool_13 cj = true → FinImplies Eq25 (EqAt (repOf cj))) ∧
    (qRowBool_13 cj = false → ¬ FinImplies Eq25 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_13_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun _ => q_13_2) (fun h => Bool.noConfusion h)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_13_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_13_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun _ => q_13_13) (fun h => Bool.noConfusion h)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_13_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun _ => q_13_34) (fun h => Bool.noConfusion h)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_13_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun _ => q_13_59) (fun h => Bool.noConfusion h)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_13_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_13_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_13_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun _ => q_13_87) (fun h => Bool.noConfusion h)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_13_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_13_103)

theorem qRowComplete_14 (cj : Fin 104) :
    (qRowBool_14 cj = true → FinImplies Eq27 (EqAt (repOf cj))) ∧
    (qRowBool_14 cj = false → ¬ FinImplies Eq27 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_14_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun _ => q_14_2) (fun h => Bool.noConfusion h)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_14_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_14_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun _ => q_14_14) (fun h => Bool.noConfusion h)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_14_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun _ => q_14_35) (fun h => Bool.noConfusion h)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun _ => q_14_43) (fun h => Bool.noConfusion h)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_14_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun _ => q_14_48) (fun h => Bool.noConfusion h)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun _ => q_14_51) (fun h => Bool.noConfusion h)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun _ => q_14_58) (fun h => Bool.noConfusion h)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun _ => q_14_62) (fun h => Bool.noConfusion h)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_14_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_14_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun _ => q_14_81) (fun h => Bool.noConfusion h)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_14_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_14_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_14_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun _ => q_14_102) (fun h => Bool.noConfusion h)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_14_103)

theorem qRowComplete_15 (cj : Fin 104) :
    (qRowBool_15 cj = true → FinImplies Eq30 (EqAt (repOf cj))) ∧
    (qRowBool_15 cj = false → ¬ FinImplies Eq30 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_15_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_15_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun _ => q_15_15) (fun h => Bool.noConfusion h)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_15_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun _ => q_15_48) (fun h => Bool.noConfusion h)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun _ => q_15_50) (fun h => Bool.noConfusion h)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun _ => q_15_51) (fun h => Bool.noConfusion h)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun _ => q_15_52) (fun h => Bool.noConfusion h)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun _ => q_15_55) (fun h => Bool.noConfusion h)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_15_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun _ => q_15_75) (fun h => Bool.noConfusion h)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_15_103)

theorem qRowComplete_16 (cj : Fin 104) :
    (qRowBool_16 cj = true → FinImplies Eq37 (EqAt (repOf cj))) ∧
    (qRowBool_16 cj = false → ¬ FinImplies Eq37 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_16_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun _ => q_16_16) (fun h => Bool.noConfusion h)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_16_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_16_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_16_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_16_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_16_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun _ => q_16_75) (fun h => Bool.noConfusion h)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun _ => q_16_76) (fun h => Bool.noConfusion h)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_16_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun _ => q_16_78) (fun h => Bool.noConfusion h)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun _ => q_16_79) (fun h => Bool.noConfusion h)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_16_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_16_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_16_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun _ => q_16_87) (fun h => Bool.noConfusion h)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun _ => q_16_88) (fun h => Bool.noConfusion h)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_16_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_16_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun _ => q_16_99) (fun h => Bool.noConfusion h)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun _ => q_16_100) (fun h => Bool.noConfusion h)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_16_103)

theorem qRowComplete_17 (cj : Fin 104) :
    (qRowBool_17 cj = true → FinImplies Eq38 (EqAt (repOf cj))) ∧
    (qRowBool_17 cj = false → ¬ FinImplies Eq38 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_17_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun _ => q_17_17) (fun h => Bool.noConfusion h)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_17_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_17_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_17_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_17_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun _ => q_17_94) (fun h => Bool.noConfusion h)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_17_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_17_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun _ => q_17_100) (fun h => Bool.noConfusion h)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_17_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun _ => q_17_102) (fun h => Bool.noConfusion h)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun _ => q_17_103) (fun h => Bool.noConfusion h)

theorem qRowComplete_18 (cj : Fin 104) :
    (qRowBool_18 cj = true → FinImplies Eq39 (EqAt (repOf cj))) ∧
    (qRowBool_18 cj = false → ¬ FinImplies Eq39 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_18_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun _ => q_18_18) (fun h => Bool.noConfusion h)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_18_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_18_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_18_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_18_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_18_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_18_103)

theorem qRowComplete_19 (cj : Fin 104) :
    (qRowBool_19 cj = true → FinImplies Eq40 (EqAt (repOf cj))) ∧
    (qRowBool_19 cj = false → ¬ FinImplies Eq40 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_19_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun _ => q_19_16) (fun h => Bool.noConfusion h)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun _ => q_19_17) (fun h => Bool.noConfusion h)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun _ => q_19_18) (fun h => Bool.noConfusion h)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun _ => q_19_19) (fun h => Bool.noConfusion h)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun _ => q_19_20) (fun h => Bool.noConfusion h)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_19_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_19_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_19_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_19_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_19_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_19_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_19_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_19_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun _ => q_19_72) (fun h => Bool.noConfusion h)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_19_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun _ => q_19_74) (fun h => Bool.noConfusion h)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun _ => q_19_75) (fun h => Bool.noConfusion h)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun _ => q_19_76) (fun h => Bool.noConfusion h)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_19_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun _ => q_19_78) (fun h => Bool.noConfusion h)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun _ => q_19_79) (fun h => Bool.noConfusion h)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun _ => q_19_80) (fun h => Bool.noConfusion h)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun _ => q_19_81) (fun h => Bool.noConfusion h)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun _ => q_19_82) (fun h => Bool.noConfusion h)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun _ => q_19_83) (fun h => Bool.noConfusion h)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_19_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_19_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_19_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun _ => q_19_87) (fun h => Bool.noConfusion h)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun _ => q_19_88) (fun h => Bool.noConfusion h)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_19_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun _ => q_19_90) (fun h => Bool.noConfusion h)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun _ => q_19_91) (fun h => Bool.noConfusion h)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_19_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun _ => q_19_93) (fun h => Bool.noConfusion h)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun _ => q_19_94) (fun h => Bool.noConfusion h)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun _ => q_19_95) (fun h => Bool.noConfusion h)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun _ => q_19_96) (fun h => Bool.noConfusion h)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_19_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_19_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun _ => q_19_99) (fun h => Bool.noConfusion h)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun _ => q_19_100) (fun h => Bool.noConfusion h)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun _ => q_19_101) (fun h => Bool.noConfusion h)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun _ => q_19_102) (fun h => Bool.noConfusion h)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun _ => q_19_103) (fun h => Bool.noConfusion h)

theorem qRowComplete_20 (cj : Fin 104) :
    (qRowBool_20 cj = true → FinImplies Eq42 (EqAt (repOf cj))) ∧
    (qRowBool_20 cj = false → ¬ FinImplies Eq42 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_20_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun _ => q_20_20) (fun h => Bool.noConfusion h)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_20_103)

theorem qRowComplete_21 (cj : Fin 104) :
    (qRowBool_21 cj = true → FinImplies Eq46 (EqAt (repOf cj))) ∧
    (qRowBool_21 cj = false → ¬ FinImplies Eq46 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_21_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_21_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_21_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_21_103)

theorem qRowComplete_22 (cj : Fin 104) :
    (qRowBool_22 cj = true → FinImplies Eq47 (EqAt (repOf cj))) ∧
    (qRowBool_22 cj = false → ¬ FinImplies Eq47 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_22_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun _ => q_22_2) (fun h => Bool.noConfusion h)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_22_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_22_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_22_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun _ => q_22_22) (fun h => Bool.noConfusion h)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_22_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_22_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_22_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_22_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_22_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_22_103)

theorem qRowComplete_23 (cj : Fin 104) :
    (qRowBool_23 cj = true → FinImplies Eq48 (EqAt (repOf cj))) ∧
    (qRowBool_23 cj = false → ¬ FinImplies Eq48 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_23_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_23_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun _ => q_23_23) (fun h => Bool.noConfusion h)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_23_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_23_103)

theorem qRowComplete_24 (cj : Fin 104) :
    (qRowBool_24 cj = true → FinImplies Eq51 (EqAt (repOf cj))) ∧
    (qRowBool_24 cj = false → ¬ FinImplies Eq51 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_24_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_24_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun _ => q_24_23) (fun h => Bool.noConfusion h)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun _ => q_24_24) (fun h => Bool.noConfusion h)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun _ => q_24_26) (fun h => Bool.noConfusion h)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_24_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_24_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_24_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_24_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_24_103)

theorem qRowComplete_25 (cj : Fin 104) :
    (qRowBool_25 cj = true → FinImplies Eq52 (EqAt (repOf cj))) ∧
    (qRowBool_25 cj = false → ¬ FinImplies Eq52 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_25_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun _ => q_25_2) (fun h => Bool.noConfusion h)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_25_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_25_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_25_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun _ => q_25_25) (fun h => Bool.noConfusion h)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_25_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_25_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_25_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_25_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_25_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_25_103)

end

end SelfDistributive.QuotientMatrix
