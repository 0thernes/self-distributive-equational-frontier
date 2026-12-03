module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.ClassEquiv
public import SelfDistributive.QuotientMatrix.Shard09
public import SelfDistributive.QuotientMatrix.Shard10
public import SelfDistributive.QuotientMatrix.Shard11

/-! # Quotient Poset Row Dispatchers — Block 5 (classes 65..77) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.ClassEquiv

@[expose] public section

theorem qRowComplete_65 (cj : Fin 104) :
    (qRowBool_65 cj = true → FinImplies Eq306 (EqAt (repOf cj))) ∧
    (qRowBool_65 cj = false → ¬ FinImplies Eq306 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_65_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_65_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_65_103)

theorem qRowComplete_66 (cj : Fin 104) :
    (qRowBool_66 cj = true → FinImplies Eq307 (EqAt (repOf cj))) ∧
    (qRowBool_66 cj = false → ¬ FinImplies Eq307 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_66_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_66_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_66_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_66_103)

theorem qRowComplete_67 (cj : Fin 104) :
    (qRowBool_67 cj = true → FinImplies Eq308 (EqAt (repOf cj))) ∧
    (qRowBool_67 cj = false → ¬ FinImplies Eq308 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_67_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_67_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_67_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_67_103)

theorem qRowComplete_68 (cj : Fin 104) :
    (qRowBool_68 cj = true → FinImplies Eq309 (EqAt (repOf cj))) ∧
    (qRowBool_68 cj = false → ¬ FinImplies Eq309 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_68_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_68_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_68_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_68_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_68_103)

theorem qRowComplete_69 (cj : Fin 104) :
    (qRowBool_69 cj = true → FinImplies Eq310 (EqAt (repOf cj))) ∧
    (qRowBool_69 cj = false → ¬ FinImplies Eq310 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_69_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_69_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_69_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_69_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_69_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_69_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_69_103)

theorem qRowComplete_70 (cj : Fin 104) :
    (qRowBool_70 cj = true → FinImplies Eq311 (EqAt (repOf cj))) ∧
    (qRowBool_70 cj = false → ¬ FinImplies Eq311 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_70_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_70_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_70_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_70_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_70_103)

theorem qRowComplete_71 (cj : Fin 104) :
    (qRowBool_71 cj = true → FinImplies Eq312 (EqAt (repOf cj))) ∧
    (qRowBool_71 cj = false → ¬ FinImplies Eq312 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_71_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_71_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_71_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_71_103)

theorem qRowComplete_72 (cj : Fin 104) :
    (qRowBool_72 cj = true → FinImplies Eq313 (EqAt (repOf cj))) ∧
    (qRowBool_72 cj = false → ¬ FinImplies Eq313 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_72_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun _ => q_72_18) (fun h => Bool.noConfusion h)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_72_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_72_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_72_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_72_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_72_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_72_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_72_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun _ => q_72_72) (fun h => Bool.noConfusion h)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_72_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun _ => q_72_74) (fun h => Bool.noConfusion h)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_72_103)

theorem qRowComplete_73 (cj : Fin 104) :
    (qRowBool_73 cj = true → FinImplies Eq314 (EqAt (repOf cj))) ∧
    (qRowBool_73 cj = false → ¬ FinImplies Eq314 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_73_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_73_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_73_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_73_103)

theorem qRowComplete_74 (cj : Fin 104) :
    (qRowBool_74 cj = true → FinImplies Eq317 (EqAt (repOf cj))) ∧
    (qRowBool_74 cj = false → ¬ FinImplies Eq317 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_74_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_74_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_74_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_74_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_74_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun _ => q_74_74) (fun h => Bool.noConfusion h)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_74_103)

theorem qRowComplete_75 (cj : Fin 104) :
    (qRowBool_75 cj = true → FinImplies Eq322 (EqAt (repOf cj))) ∧
    (qRowBool_75 cj = false → ¬ FinImplies Eq322 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_75_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_75_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun _ => q_75_75) (fun h => Bool.noConfusion h)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_84)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_75_103)

theorem qRowComplete_76 (cj : Fin 104) :
    (qRowBool_76 cj = true → FinImplies Eq324 (EqAt (repOf cj))) ∧
    (qRowBool_76 cj = false → ¬ FinImplies Eq324 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_76_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_76_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun _ => q_76_76) (fun h => Bool.noConfusion h)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_76_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_76_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_76_103)

theorem qRowComplete_77 (cj : Fin 104) :
    (qRowBool_77 cj = true → FinImplies Eq325 (EqAt (repOf cj))) ∧
    (qRowBool_77 cj = false → ¬ FinImplies Eq325 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_77_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_77_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_77_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_77_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_77_103)

end

end SelfDistributive.QuotientMatrix
