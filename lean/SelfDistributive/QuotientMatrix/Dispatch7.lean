module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.ClassEquiv
public import SelfDistributive.QuotientMatrix.Shard13
public import SelfDistributive.QuotientMatrix.Shard14
public import SelfDistributive.QuotientMatrix.Shard15

/-! # Quotient Poset Row Dispatchers — Block 7 (classes 91..103) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.ClassEquiv

@[expose] public section

theorem qRowComplete_91 (cj : Fin 104) :
    (qRowBool_91 cj = true → FinImplies Eq365 (EqAt (repOf cj))) ∧
    (qRowBool_91 cj = false → ¬ FinImplies Eq365 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_91_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun _ => q_91_18) (fun h => Bool.noConfusion h)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_91_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_91_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_91_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_91_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_91_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_91_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_91_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun _ => q_91_72) (fun h => Bool.noConfusion h)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_91_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun _ => q_91_74) (fun h => Bool.noConfusion h)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_91_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_91_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_91_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun _ => q_91_87) (fun h => Bool.noConfusion h)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun _ => q_91_88) (fun h => Bool.noConfusion h)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_91_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun _ => q_91_90) (fun h => Bool.noConfusion h)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun _ => q_91_91) (fun h => Bool.noConfusion h)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_91_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun _ => q_91_93) (fun h => Bool.noConfusion h)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun _ => q_91_94) (fun h => Bool.noConfusion h)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun _ => q_91_95) (fun h => Bool.noConfusion h)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun _ => q_91_96) (fun h => Bool.noConfusion h)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_91_103)

theorem qRowComplete_92 (cj : Fin 104) :
    (qRowBool_92 cj = true → FinImplies Eq366 (EqAt (repOf cj))) ∧
    (qRowBool_92 cj = false → ¬ FinImplies Eq366 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_92_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_92_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_92_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_92_103)

theorem qRowComplete_93 (cj : Fin 104) :
    (qRowBool_93 cj = true → FinImplies Eq367 (EqAt (repOf cj))) ∧
    (qRowBool_93 cj = false → ¬ FinImplies Eq367 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_93_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun _ => q_93_18) (fun h => Bool.noConfusion h)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_93_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_93_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_93_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_93_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_93_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_93_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_93_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun _ => q_93_72) (fun h => Bool.noConfusion h)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_93_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun _ => q_93_74) (fun h => Bool.noConfusion h)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_93_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_93_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_93_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun _ => q_93_93) (fun h => Bool.noConfusion h)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_93_103)

theorem qRowComplete_94 (cj : Fin 104) :
    (qRowBool_94 cj = true → FinImplies Eq369 (EqAt (repOf cj))) ∧
    (qRowBool_94 cj = false → ¬ FinImplies Eq369 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_94_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_94_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_94_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_94_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_94_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun _ => q_94_94) (fun h => Bool.noConfusion h)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_94_103)

theorem qRowComplete_95 (cj : Fin 104) :
    (qRowBool_95 cj = true → FinImplies Eq370 (EqAt (repOf cj))) ∧
    (qRowBool_95 cj = false → ¬ FinImplies Eq370 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_95_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun _ => q_95_18) (fun h => Bool.noConfusion h)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_95_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_95_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_95_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_95_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_95_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_95_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_95_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun _ => q_95_72) (fun h => Bool.noConfusion h)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_95_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun _ => q_95_74) (fun h => Bool.noConfusion h)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_95_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_95_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_95_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun _ => q_95_90) (fun h => Bool.noConfusion h)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_95_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun _ => q_95_93) (fun h => Bool.noConfusion h)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun _ => q_95_95) (fun h => Bool.noConfusion h)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_95_103)

theorem qRowComplete_96 (cj : Fin 104) :
    (qRowBool_96 cj = true → FinImplies Eq371 (EqAt (repOf cj))) ∧
    (qRowBool_96 cj = false → ¬ FinImplies Eq371 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_96_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun _ => q_96_18) (fun h => Bool.noConfusion h)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_96_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_96_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun _ => q_96_67) (fun h => Bool.noConfusion h)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun _ => q_96_68) (fun h => Bool.noConfusion h)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun _ => q_96_69) (fun h => Bool.noConfusion h)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun _ => q_96_70) (fun h => Bool.noConfusion h)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun _ => q_96_71) (fun h => Bool.noConfusion h)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun _ => q_96_72) (fun h => Bool.noConfusion h)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun _ => q_96_73) (fun h => Bool.noConfusion h)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun _ => q_96_74) (fun h => Bool.noConfusion h)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_96_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_96_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun _ => q_96_87) (fun h => Bool.noConfusion h)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_96_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_96_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun _ => q_96_93) (fun h => Bool.noConfusion h)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun _ => q_96_96) (fun h => Bool.noConfusion h)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_96_103)

theorem qRowComplete_97 (cj : Fin 104) :
    (qRowBool_97 cj = true → FinImplies Eq374 (EqAt (repOf cj))) ∧
    (qRowBool_97 cj = false → ¬ FinImplies Eq374 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_97_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_97_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_97_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_97_103)

theorem qRowComplete_98 (cj : Fin 104) :
    (qRowBool_98 cj = true → FinImplies Eq377 (EqAt (repOf cj))) ∧
    (qRowBool_98 cj = false → ¬ FinImplies Eq377 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_98_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_98_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_98_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_98_103)

theorem qRowComplete_99 (cj : Fin 104) :
    (qRowBool_99 cj = true → FinImplies Eq378 (EqAt (repOf cj))) ∧
    (qRowBool_99 cj = false → ¬ FinImplies Eq378 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_99_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_99_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun _ => q_99_66) (fun h => Bool.noConfusion h)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun _ => q_99_76) (fun h => Bool.noConfusion h)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_99_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun _ => q_99_78) (fun h => Bool.noConfusion h)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_99_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun _ => q_99_85) (fun h => Bool.noConfusion h)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_99_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun _ => q_99_99) (fun h => Bool.noConfusion h)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_99_103)

theorem qRowComplete_100 (cj : Fin 104) :
    (qRowBool_100 cj = true → FinImplies Eq380 (EqAt (repOf cj))) ∧
    (qRowBool_100 cj = false → ¬ FinImplies Eq380 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_100_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_100_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_100_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_100_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_100_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun _ => q_100_100) (fun h => Bool.noConfusion h)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_100_103)

theorem qRowComplete_101 (cj : Fin 104) :
    (qRowBool_101 cj = true → FinImplies Eq383 (EqAt (repOf cj))) ∧
    (qRowBool_101 cj = false → ¬ FinImplies Eq383 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_101_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_101_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_101_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_101_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_101_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun _ => q_101_101) (fun h => Bool.noConfusion h)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_101_103)

theorem qRowComplete_102 (cj : Fin 104) :
    (qRowBool_102 cj = true → FinImplies Eq384 (EqAt (repOf cj))) ∧
    (qRowBool_102 cj = false → ¬ FinImplies Eq384 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_102_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_102_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun _ => q_102_102) (fun h => Bool.noConfusion h)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_102_103)

theorem qRowComplete_103 (cj : Fin 104) :
    (qRowBool_103 cj = true → FinImplies Eq394 (EqAt (repOf cj))) ∧
    (qRowBool_103 cj = false → ¬ FinImplies Eq394 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_103_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_103_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_103_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_103_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_103_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun _ => q_103_102) (fun h => Bool.noConfusion h)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun _ => q_103_103) (fun h => Bool.noConfusion h)

end

end SelfDistributive.QuotientMatrix
