module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.ClassEquiv
public import SelfDistributive.QuotientMatrix.Shard03
public import SelfDistributive.QuotientMatrix.Shard04
public import SelfDistributive.QuotientMatrix.Shard05

/-! # Quotient Poset Row Dispatchers — Block 2 (classes 26..38) -/

namespace SelfDistributive.QuotientMatrix

open SelfDistributive SelfDistributive.Equations SelfDistributive.ClassEquiv

@[expose] public section

theorem qRowComplete_26 (cj : Fin 104) :
    (qRowBool_26 cj = true → FinImplies Eq54 (EqAt (repOf cj))) ∧
    (qRowBool_26 cj = false → ¬ FinImplies Eq54 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_26_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_26_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun _ => q_26_26) (fun h => Bool.noConfusion h)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_26_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_26_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_26_103)

theorem qRowComplete_27 (cj : Fin 104) :
    (qRowBool_27 cj = true → FinImplies Eq61 (EqAt (repOf cj))) ∧
    (qRowBool_27 cj = false → ¬ FinImplies Eq61 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_27_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun _ => q_27_17) (fun h => Bool.noConfusion h)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_27_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun _ => q_27_23) (fun h => Bool.noConfusion h)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun _ => q_27_24) (fun h => Bool.noConfusion h)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun _ => q_27_26) (fun h => Bool.noConfusion h)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun _ => q_27_27) (fun h => Bool.noConfusion h)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun _ => q_27_29) (fun h => Bool.noConfusion h)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun _ => q_27_30) (fun h => Bool.noConfusion h)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun _ => q_27_32) (fun h => Bool.noConfusion h)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_27_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun _ => q_27_86) (fun h => Bool.noConfusion h)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun _ => q_27_89) (fun h => Bool.noConfusion h)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun _ => q_27_92) (fun h => Bool.noConfusion h)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun _ => q_27_94) (fun h => Bool.noConfusion h)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_27_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun _ => q_27_98) (fun h => Bool.noConfusion h)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun _ => q_27_100) (fun h => Bool.noConfusion h)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_27_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun _ => q_27_102) (fun h => Bool.noConfusion h)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun _ => q_27_103) (fun h => Bool.noConfusion h)

theorem qRowComplete_28 (cj : Fin 104) :
    (qRowBool_28 cj = true → FinImplies Eq62 (EqAt (repOf cj))) ∧
    (qRowBool_28 cj = false → ¬ FinImplies Eq62 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_28_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun _ => q_28_2) (fun h => Bool.noConfusion h)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_28_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_28_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_28_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun _ => q_28_28) (fun h => Bool.noConfusion h)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_28_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_28_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_28_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_28_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_28_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_28_103)

theorem qRowComplete_29 (cj : Fin 104) :
    (qRowBool_29 cj = true → FinImplies Eq64 (EqAt (repOf cj))) ∧
    (qRowBool_29 cj = false → ¬ FinImplies Eq64 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_29_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_29_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun _ => q_29_29) (fun h => Bool.noConfusion h)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_29_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_29_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_29_103)

theorem qRowComplete_30 (cj : Fin 104) :
    (qRowBool_30 cj = true → FinImplies Eq71 (EqAt (repOf cj))) ∧
    (qRowBool_30 cj = false → ¬ FinImplies Eq71 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_30_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_30_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun _ => q_30_26) (fun h => Bool.noConfusion h)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun _ => q_30_30) (fun h => Bool.noConfusion h)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_30_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_30_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_30_103)

theorem qRowComplete_31 (cj : Fin 104) :
    (qRowBool_31 cj = true → FinImplies Eq72 (EqAt (repOf cj))) ∧
    (qRowBool_31 cj = false → ¬ FinImplies Eq72 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_31_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun _ => q_31_2) (fun h => Bool.noConfusion h)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_31_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_31_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_31_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun _ => q_31_31) (fun h => Bool.noConfusion h)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_31_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_31_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_31_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_31_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_31_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_31_103)

theorem qRowComplete_32 (cj : Fin 104) :
    (qRowBool_32 cj = true → FinImplies Eq74 (EqAt (repOf cj))) ∧
    (qRowBool_32 cj = false → ¬ FinImplies Eq74 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_32_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_5)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_32_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun _ => q_32_32) (fun h => Bool.noConfusion h)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_32_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_32_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_32_103)

theorem qRowComplete_33 (cj : Fin 104) :
    (qRowBool_33 cj = true → FinImplies Eq100 (EqAt (repOf cj))) ∧
    (qRowBool_33 cj = false → ¬ FinImplies Eq100 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_33_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_33_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun _ => q_33_33) (fun h => Bool.noConfusion h)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_33_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_33_103)

theorem qRowComplete_34 (cj : Fin 104) :
    (qRowBool_34 cj = true → FinImplies Eq101 (EqAt (repOf cj))) ∧
    (qRowBool_34 cj = false → ¬ FinImplies Eq101 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_34_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun _ => q_34_2) (fun h => Bool.noConfusion h)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_34_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_34_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_34_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun _ => q_34_34) (fun h => Bool.noConfusion h)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_34_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_34_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_34_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_34_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_34_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_34_103)

theorem qRowComplete_35 (cj : Fin 104) :
    (qRowBool_35 cj = true → FinImplies Eq103 (EqAt (repOf cj))) ∧
    (qRowBool_35 cj = false → ¬ FinImplies Eq103 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_35_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_35_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun _ => q_35_35) (fun h => Bool.noConfusion h)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_35_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_97)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_35_103)

theorem qRowComplete_36 (cj : Fin 104) :
    (qRowBool_36 cj = true → FinImplies Eq116 (EqAt (repOf cj))) ∧
    (qRowBool_36 cj = false → ¬ FinImplies Eq116 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_36_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_36_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun _ => q_36_36) (fun h => Bool.noConfusion h)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_36_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_36_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_36_103)

theorem qRowComplete_37 (cj : Fin 104) :
    (qRowBool_37 cj = true → FinImplies Eq117 (EqAt (repOf cj))) ∧
    (qRowBool_37 cj = false → ¬ FinImplies Eq117 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_37_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun _ => q_37_2) (fun h => Bool.noConfusion h)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_37_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun _ => q_37_11) (fun h => Bool.noConfusion h)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun _ => q_37_21) (fun h => Bool.noConfusion h)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun _ => q_37_37) (fun h => Bool.noConfusion h)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_38)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun _ => q_37_45) (fun h => Bool.noConfusion h)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun _ => q_37_65) (fun h => Bool.noConfusion h)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun _ => q_37_77) (fun h => Bool.noConfusion h)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_37_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_37_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_37_103)

theorem qRowComplete_38 (cj : Fin 104) :
    (qRowBool_38 cj = true → FinImplies Eq123 (EqAt (repOf cj))) ∧
    (qRowBool_38 cj = false → ¬ FinImplies Eq123 (EqAt (repOf cj))) := by
  have hlo0 : 0 ≤ cj.val := Nat.zero_le _
  have hhi0 : cj.val < 104 := cj.isLt
  if h_0_52 : cj.val < 52 then
    if h_0_26 : cj.val < 26 then
      if h_0_13 : cj.val < 13 then
        if h_0_6 : cj.val < 6 then
          if h_0_3 : cj.val < 3 then
            if h_0_1 : cj.val < 1 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : cj = ⟨0, by decide⟩)]; exact And.intro (fun _ => q_38_0) (fun h => Bool.noConfusion h)
            else
              have h_0_1ge : 1 ≤ cj.val := Nat.le_of_not_lt h_0_1
              if h_1_2 : cj.val < 2 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : cj = ⟨1, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_1)
              else
                have h_1_2ge : 2 ≤ cj.val := Nat.le_of_not_lt h_1_2
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : cj = ⟨2, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_2)
          else
            have h_0_3ge : 3 ≤ cj.val := Nat.le_of_not_lt h_0_3
            if h_3_4 : cj.val < 4 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : cj = ⟨3, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_3)
            else
              have h_3_4ge : 4 ≤ cj.val := Nat.le_of_not_lt h_3_4
              if h_4_5 : cj.val < 5 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : cj = ⟨4, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_4)
              else
                have h_4_5ge : 5 ≤ cj.val := Nat.le_of_not_lt h_4_5
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : cj = ⟨5, by decide⟩)]; exact And.intro (fun _ => q_38_5) (fun h => Bool.noConfusion h)
        else
          have h_0_6ge : 6 ≤ cj.val := Nat.le_of_not_lt h_0_6
          if h_6_9 : cj.val < 9 then
            if h_6_7 : cj.val < 7 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : cj = ⟨6, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_6)
            else
              have h_6_7ge : 7 ≤ cj.val := Nat.le_of_not_lt h_6_7
              if h_7_8 : cj.val < 8 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : cj = ⟨7, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_7)
              else
                have h_7_8ge : 8 ≤ cj.val := Nat.le_of_not_lt h_7_8
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : cj = ⟨8, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_8)
          else
            have h_6_9ge : 9 ≤ cj.val := Nat.le_of_not_lt h_6_9
            if h_9_11 : cj.val < 11 then
              if h_9_10 : cj.val < 10 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : cj = ⟨9, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_9)
              else
                have h_9_10ge : 10 ≤ cj.val := Nat.le_of_not_lt h_9_10
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_11) h_9_10ge) : cj = ⟨10, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_10)
            else
              have h_9_11ge : 11 ≤ cj.val := Nat.le_of_not_lt h_9_11
              if h_11_12 : cj.val < 12 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_11_12) h_9_11ge) : cj = ⟨11, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_11)
              else
                have h_11_12ge : 12 ≤ cj.val := Nat.le_of_not_lt h_11_12
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_13) h_11_12ge) : cj = ⟨12, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_12)
      else
        have h_0_13ge : 13 ≤ cj.val := Nat.le_of_not_lt h_0_13
        if h_13_19 : cj.val < 19 then
          if h_13_16 : cj.val < 16 then
            if h_13_14 : cj.val < 14 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_0_13ge) : cj = ⟨13, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_13)
            else
              have h_13_14ge : 14 ≤ cj.val := Nat.le_of_not_lt h_13_14
              if h_14_15 : cj.val < 15 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_14_15) h_13_14ge) : cj = ⟨14, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_14)
              else
                have h_14_15ge : 15 ≤ cj.val := Nat.le_of_not_lt h_14_15
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_16) h_14_15ge) : cj = ⟨15, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_15)
          else
            have h_13_16ge : 16 ≤ cj.val := Nat.le_of_not_lt h_13_16
            if h_16_17 : cj.val < 17 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_13_16ge) : cj = ⟨16, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_16)
            else
              have h_16_17ge : 17 ≤ cj.val := Nat.le_of_not_lt h_16_17
              if h_17_18 : cj.val < 18 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_17_18) h_16_17ge) : cj = ⟨17, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_17)
              else
                have h_17_18ge : 18 ≤ cj.val := Nat.le_of_not_lt h_17_18
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_19) h_17_18ge) : cj = ⟨18, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_18)
        else
          have h_13_19ge : 19 ≤ cj.val := Nat.le_of_not_lt h_13_19
          if h_19_22 : cj.val < 22 then
            if h_19_20 : cj.val < 20 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_13_19ge) : cj = ⟨19, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_19)
            else
              have h_19_20ge : 20 ≤ cj.val := Nat.le_of_not_lt h_19_20
              if h_20_21 : cj.val < 21 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_20_21) h_19_20ge) : cj = ⟨20, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_20)
              else
                have h_20_21ge : 21 ≤ cj.val := Nat.le_of_not_lt h_20_21
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_22) h_20_21ge) : cj = ⟨21, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_21)
          else
            have h_19_22ge : 22 ≤ cj.val := Nat.le_of_not_lt h_19_22
            if h_22_24 : cj.val < 24 then
              if h_22_23 : cj.val < 23 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_23) h_19_22ge) : cj = ⟨22, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_22)
              else
                have h_22_23ge : 23 ≤ cj.val := Nat.le_of_not_lt h_22_23
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_22_24) h_22_23ge) : cj = ⟨23, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_23)
            else
              have h_22_24ge : 24 ≤ cj.val := Nat.le_of_not_lt h_22_24
              if h_24_25 : cj.val < 25 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_24_25) h_22_24ge) : cj = ⟨24, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_24)
              else
                have h_24_25ge : 25 ≤ cj.val := Nat.le_of_not_lt h_24_25
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_26) h_24_25ge) : cj = ⟨25, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_25)
    else
      have h_0_26ge : 26 ≤ cj.val := Nat.le_of_not_lt h_0_26
      if h_26_39 : cj.val < 39 then
        if h_26_32 : cj.val < 32 then
          if h_26_29 : cj.val < 29 then
            if h_26_27 : cj.val < 27 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_0_26ge) : cj = ⟨26, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_26)
            else
              have h_26_27ge : 27 ≤ cj.val := Nat.le_of_not_lt h_26_27
              if h_27_28 : cj.val < 28 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_27_28) h_26_27ge) : cj = ⟨27, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_27)
              else
                have h_27_28ge : 28 ≤ cj.val := Nat.le_of_not_lt h_27_28
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_29) h_27_28ge) : cj = ⟨28, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_28)
          else
            have h_26_29ge : 29 ≤ cj.val := Nat.le_of_not_lt h_26_29
            if h_29_30 : cj.val < 30 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_26_29ge) : cj = ⟨29, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_29)
            else
              have h_29_30ge : 30 ≤ cj.val := Nat.le_of_not_lt h_29_30
              if h_30_31 : cj.val < 31 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_30_31) h_29_30ge) : cj = ⟨30, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_30)
              else
                have h_30_31ge : 31 ≤ cj.val := Nat.le_of_not_lt h_30_31
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_32) h_30_31ge) : cj = ⟨31, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_31)
        else
          have h_26_32ge : 32 ≤ cj.val := Nat.le_of_not_lt h_26_32
          if h_32_35 : cj.val < 35 then
            if h_32_33 : cj.val < 33 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_26_32ge) : cj = ⟨32, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_32)
            else
              have h_32_33ge : 33 ≤ cj.val := Nat.le_of_not_lt h_32_33
              if h_33_34 : cj.val < 34 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_33_34) h_32_33ge) : cj = ⟨33, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_33)
              else
                have h_33_34ge : 34 ≤ cj.val := Nat.le_of_not_lt h_33_34
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_35) h_33_34ge) : cj = ⟨34, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_34)
          else
            have h_32_35ge : 35 ≤ cj.val := Nat.le_of_not_lt h_32_35
            if h_35_37 : cj.val < 37 then
              if h_35_36 : cj.val < 36 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_36) h_32_35ge) : cj = ⟨35, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_35)
              else
                have h_35_36ge : 36 ≤ cj.val := Nat.le_of_not_lt h_35_36
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_35_37) h_35_36ge) : cj = ⟨36, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_36)
            else
              have h_35_37ge : 37 ≤ cj.val := Nat.le_of_not_lt h_35_37
              if h_37_38 : cj.val < 38 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_37_38) h_35_37ge) : cj = ⟨37, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_37)
              else
                have h_37_38ge : 38 ≤ cj.val := Nat.le_of_not_lt h_37_38
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_39) h_37_38ge) : cj = ⟨38, by decide⟩)]; exact And.intro (fun _ => q_38_38) (fun h => Bool.noConfusion h)
      else
        have h_26_39ge : 39 ≤ cj.val := Nat.le_of_not_lt h_26_39
        if h_39_45 : cj.val < 45 then
          if h_39_42 : cj.val < 42 then
            if h_39_40 : cj.val < 40 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_26_39ge) : cj = ⟨39, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_39)
            else
              have h_39_40ge : 40 ≤ cj.val := Nat.le_of_not_lt h_39_40
              if h_40_41 : cj.val < 41 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_40_41) h_39_40ge) : cj = ⟨40, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_40)
              else
                have h_40_41ge : 41 ≤ cj.val := Nat.le_of_not_lt h_40_41
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_42) h_40_41ge) : cj = ⟨41, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_41)
          else
            have h_39_42ge : 42 ≤ cj.val := Nat.le_of_not_lt h_39_42
            if h_42_43 : cj.val < 43 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_39_42ge) : cj = ⟨42, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_42)
            else
              have h_42_43ge : 43 ≤ cj.val := Nat.le_of_not_lt h_42_43
              if h_43_44 : cj.val < 44 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_43_44) h_42_43ge) : cj = ⟨43, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_43)
              else
                have h_43_44ge : 44 ≤ cj.val := Nat.le_of_not_lt h_43_44
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_45) h_43_44ge) : cj = ⟨44, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_44)
        else
          have h_39_45ge : 45 ≤ cj.val := Nat.le_of_not_lt h_39_45
          if h_45_48 : cj.val < 48 then
            if h_45_46 : cj.val < 46 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_39_45ge) : cj = ⟨45, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_45)
            else
              have h_45_46ge : 46 ≤ cj.val := Nat.le_of_not_lt h_45_46
              if h_46_47 : cj.val < 47 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_46_47) h_45_46ge) : cj = ⟨46, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_46)
              else
                have h_46_47ge : 47 ≤ cj.val := Nat.le_of_not_lt h_46_47
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_48) h_46_47ge) : cj = ⟨47, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_47)
          else
            have h_45_48ge : 48 ≤ cj.val := Nat.le_of_not_lt h_45_48
            if h_48_50 : cj.val < 50 then
              if h_48_49 : cj.val < 49 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_49) h_45_48ge) : cj = ⟨48, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_48)
              else
                have h_48_49ge : 49 ≤ cj.val := Nat.le_of_not_lt h_48_49
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_48_50) h_48_49ge) : cj = ⟨49, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_49)
            else
              have h_48_50ge : 50 ≤ cj.val := Nat.le_of_not_lt h_48_50
              if h_50_51 : cj.val < 51 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_50_51) h_48_50ge) : cj = ⟨50, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_50)
              else
                have h_50_51ge : 51 ≤ cj.val := Nat.le_of_not_lt h_50_51
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_52) h_50_51ge) : cj = ⟨51, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_51)
  else
    have h_0_52ge : 52 ≤ cj.val := Nat.le_of_not_lt h_0_52
    if h_52_78 : cj.val < 78 then
      if h_52_65 : cj.val < 65 then
        if h_52_58 : cj.val < 58 then
          if h_52_55 : cj.val < 55 then
            if h_52_53 : cj.val < 53 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_0_52ge) : cj = ⟨52, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_52)
            else
              have h_52_53ge : 53 ≤ cj.val := Nat.le_of_not_lt h_52_53
              if h_53_54 : cj.val < 54 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_53_54) h_52_53ge) : cj = ⟨53, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_53)
              else
                have h_53_54ge : 54 ≤ cj.val := Nat.le_of_not_lt h_53_54
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_55) h_53_54ge) : cj = ⟨54, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_54)
          else
            have h_52_55ge : 55 ≤ cj.val := Nat.le_of_not_lt h_52_55
            if h_55_56 : cj.val < 56 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_52_55ge) : cj = ⟨55, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_55)
            else
              have h_55_56ge : 56 ≤ cj.val := Nat.le_of_not_lt h_55_56
              if h_56_57 : cj.val < 57 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_56_57) h_55_56ge) : cj = ⟨56, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_56)
              else
                have h_56_57ge : 57 ≤ cj.val := Nat.le_of_not_lt h_56_57
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_58) h_56_57ge) : cj = ⟨57, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_57)
        else
          have h_52_58ge : 58 ≤ cj.val := Nat.le_of_not_lt h_52_58
          if h_58_61 : cj.val < 61 then
            if h_58_59 : cj.val < 59 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_52_58ge) : cj = ⟨58, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_58)
            else
              have h_58_59ge : 59 ≤ cj.val := Nat.le_of_not_lt h_58_59
              if h_59_60 : cj.val < 60 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_59_60) h_58_59ge) : cj = ⟨59, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_59)
              else
                have h_59_60ge : 60 ≤ cj.val := Nat.le_of_not_lt h_59_60
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_61) h_59_60ge) : cj = ⟨60, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_60)
          else
            have h_58_61ge : 61 ≤ cj.val := Nat.le_of_not_lt h_58_61
            if h_61_63 : cj.val < 63 then
              if h_61_62 : cj.val < 62 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_58_61ge) : cj = ⟨61, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_61)
              else
                have h_61_62ge : 62 ≤ cj.val := Nat.le_of_not_lt h_61_62
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_63) h_61_62ge) : cj = ⟨62, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_62)
            else
              have h_61_63ge : 63 ≤ cj.val := Nat.le_of_not_lt h_61_63
              if h_63_64 : cj.val < 64 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_61_63ge) : cj = ⟨63, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_63)
              else
                have h_63_64ge : 64 ≤ cj.val := Nat.le_of_not_lt h_63_64
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_65) h_63_64ge) : cj = ⟨64, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_64)
      else
        have h_52_65ge : 65 ≤ cj.val := Nat.le_of_not_lt h_52_65
        if h_65_71 : cj.val < 71 then
          if h_65_68 : cj.val < 68 then
            if h_65_66 : cj.val < 66 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_66) h_52_65ge) : cj = ⟨65, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_65)
            else
              have h_65_66ge : 66 ≤ cj.val := Nat.le_of_not_lt h_65_66
              if h_66_67 : cj.val < 67 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_65_66ge) : cj = ⟨66, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_66)
              else
                have h_66_67ge : 67 ≤ cj.val := Nat.le_of_not_lt h_66_67
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_68) h_66_67ge) : cj = ⟨67, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_67)
          else
            have h_65_68ge : 68 ≤ cj.val := Nat.le_of_not_lt h_65_68
            if h_68_69 : cj.val < 69 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_68_69) h_65_68ge) : cj = ⟨68, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_68)
            else
              have h_68_69ge : 69 ≤ cj.val := Nat.le_of_not_lt h_68_69
              if h_69_70 : cj.val < 70 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_68_69ge) : cj = ⟨69, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_69)
              else
                have h_69_70ge : 70 ≤ cj.val := Nat.le_of_not_lt h_69_70
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_65_71) h_69_70ge) : cj = ⟨70, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_70)
        else
          have h_65_71ge : 71 ≤ cj.val := Nat.le_of_not_lt h_65_71
          if h_71_74 : cj.val < 74 then
            if h_71_72 : cj.val < 72 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_72) h_65_71ge) : cj = ⟨71, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_71)
            else
              have h_71_72ge : 72 ≤ cj.val := Nat.le_of_not_lt h_71_72
              if h_72_73 : cj.val < 73 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_71_72ge) : cj = ⟨72, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_72)
              else
                have h_72_73ge : 73 ≤ cj.val := Nat.le_of_not_lt h_72_73
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_71_74) h_72_73ge) : cj = ⟨73, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_73)
          else
            have h_71_74ge : 74 ≤ cj.val := Nat.le_of_not_lt h_71_74
            if h_74_76 : cj.val < 76 then
              if h_74_75 : cj.val < 75 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_71_74ge) : cj = ⟨74, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_74)
              else
                have h_74_75ge : 75 ≤ cj.val := Nat.le_of_not_lt h_74_75
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_76) h_74_75ge) : cj = ⟨75, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_75)
            else
              have h_74_76ge : 76 ≤ cj.val := Nat.le_of_not_lt h_74_76
              if h_76_77 : cj.val < 77 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_74_76ge) : cj = ⟨76, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_76)
              else
                have h_76_77ge : 77 ≤ cj.val := Nat.le_of_not_lt h_76_77
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_78) h_76_77ge) : cj = ⟨77, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_77)
    else
      have h_52_78ge : 78 ≤ cj.val := Nat.le_of_not_lt h_52_78
      if h_78_91 : cj.val < 91 then
        if h_78_84 : cj.val < 84 then
          if h_78_81 : cj.val < 81 then
            if h_78_79 : cj.val < 79 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_79) h_52_78ge) : cj = ⟨78, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_78)
            else
              have h_78_79ge : 79 ≤ cj.val := Nat.le_of_not_lt h_78_79
              if h_79_80 : cj.val < 80 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_78_79ge) : cj = ⟨79, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_79)
              else
                have h_79_80ge : 80 ≤ cj.val := Nat.le_of_not_lt h_79_80
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_81) h_79_80ge) : cj = ⟨80, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_80)
          else
            have h_78_81ge : 81 ≤ cj.val := Nat.le_of_not_lt h_78_81
            if h_81_82 : cj.val < 82 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_81_82) h_78_81ge) : cj = ⟨81, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_81)
            else
              have h_81_82ge : 82 ≤ cj.val := Nat.le_of_not_lt h_81_82
              if h_82_83 : cj.val < 83 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_81_82ge) : cj = ⟨82, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_82)
              else
                have h_82_83ge : 83 ≤ cj.val := Nat.le_of_not_lt h_82_83
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_84) h_82_83ge) : cj = ⟨83, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_83)
        else
          have h_78_84ge : 84 ≤ cj.val := Nat.le_of_not_lt h_78_84
          if h_84_87 : cj.val < 87 then
            if h_84_85 : cj.val < 85 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_85) h_78_84ge) : cj = ⟨84, by decide⟩)]; exact And.intro (fun _ => q_38_84) (fun h => Bool.noConfusion h)
            else
              have h_84_85ge : 85 ≤ cj.val := Nat.le_of_not_lt h_84_85
              if h_85_86 : cj.val < 86 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_84_85ge) : cj = ⟨85, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_85)
              else
                have h_85_86ge : 86 ≤ cj.val := Nat.le_of_not_lt h_85_86
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_84_87) h_85_86ge) : cj = ⟨86, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_86)
          else
            have h_84_87ge : 87 ≤ cj.val := Nat.le_of_not_lt h_84_87
            if h_87_89 : cj.val < 89 then
              if h_87_88 : cj.val < 88 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_84_87ge) : cj = ⟨87, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_87)
              else
                have h_87_88ge : 88 ≤ cj.val := Nat.le_of_not_lt h_87_88
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_89) h_87_88ge) : cj = ⟨88, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_88)
            else
              have h_87_89ge : 89 ≤ cj.val := Nat.le_of_not_lt h_87_89
              if h_89_90 : cj.val < 90 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_87_89ge) : cj = ⟨89, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_89)
              else
                have h_89_90ge : 90 ≤ cj.val := Nat.le_of_not_lt h_89_90
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_78_91) h_89_90ge) : cj = ⟨90, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_90)
      else
        have h_78_91ge : 91 ≤ cj.val := Nat.le_of_not_lt h_78_91
        if h_91_97 : cj.val < 97 then
          if h_91_94 : cj.val < 94 then
            if h_91_92 : cj.val < 92 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_92) h_78_91ge) : cj = ⟨91, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_91)
            else
              have h_91_92ge : 92 ≤ cj.val := Nat.le_of_not_lt h_91_92
              if h_92_93 : cj.val < 93 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_91_92ge) : cj = ⟨92, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_92)
              else
                have h_92_93ge : 93 ≤ cj.val := Nat.le_of_not_lt h_92_93
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_94) h_92_93ge) : cj = ⟨93, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_93)
          else
            have h_91_94ge : 94 ≤ cj.val := Nat.le_of_not_lt h_91_94
            if h_94_95 : cj.val < 95 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_94_95) h_91_94ge) : cj = ⟨94, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_94)
            else
              have h_94_95ge : 95 ≤ cj.val := Nat.le_of_not_lt h_94_95
              if h_95_96 : cj.val < 96 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_94_95ge) : cj = ⟨95, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_95)
              else
                have h_95_96ge : 96 ≤ cj.val := Nat.le_of_not_lt h_95_96
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_91_97) h_95_96ge) : cj = ⟨96, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_96)
        else
          have h_91_97ge : 97 ≤ cj.val := Nat.le_of_not_lt h_91_97
          if h_97_100 : cj.val < 100 then
            if h_97_98 : cj.val < 98 then
              rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_98) h_91_97ge) : cj = ⟨97, by decide⟩)]; exact And.intro (fun _ => q_38_97) (fun h => Bool.noConfusion h)
            else
              have h_97_98ge : 98 ≤ cj.val := Nat.le_of_not_lt h_97_98
              if h_98_99 : cj.val < 99 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_97_98ge) : cj = ⟨98, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_98)
              else
                have h_98_99ge : 99 ≤ cj.val := Nat.le_of_not_lt h_98_99
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_97_100) h_98_99ge) : cj = ⟨99, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_99)
          else
            have h_97_100ge : 100 ≤ cj.val := Nat.le_of_not_lt h_97_100
            if h_100_102 : cj.val < 102 then
              if h_100_101 : cj.val < 101 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_97_100ge) : cj = ⟨100, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_100)
              else
                have h_100_101ge : 101 ≤ cj.val := Nat.le_of_not_lt h_100_101
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_102) h_100_101ge) : cj = ⟨101, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_101)
            else
              have h_100_102ge : 102 ≤ cj.val := Nat.le_of_not_lt h_100_102
              if h_102_103 : cj.val < 103 then
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_100_102ge) : cj = ⟨102, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_102)
              else
                have h_102_103ge : 103 ≤ cj.val := Nat.le_of_not_lt h_102_103
                rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_102_103ge) : cj = ⟨103, by decide⟩)]; exact And.intro (fun h => Bool.noConfusion h) (fun _ => q_38_103)

end

end SelfDistributive.QuotientMatrix
