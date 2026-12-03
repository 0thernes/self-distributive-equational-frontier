module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import SelfDistributive

/-!
# Comparator Verified Solution Surface (`Solution`)

Zero-`sorry`, standard-axiom (`[propext, Classical.choice, Quot.sound]`, zero `Classical.choice` on Tracks 1, 3, 4) proofs of every headline specification
exported by `Challenge`.
-/

namespace Solution

open SelfDistributive SelfDistributive.Equations SelfDistributive.CompleteAtlas
open SelfDistributive.BadLaver SelfDistributive.Equation677 SelfDistributive.FiniteZeropotent
open SelfDistributive.AdversarialTests

@[expose] public section

theorem prove_track1_complete_finite_atlas : Challenge.Track1_CompleteFiniteAtlas :=
  ⟨master_410x410_finite_complete, atlas_exact_pair_counts.1, atlas_exact_pair_counts.2⟩

theorem prove_track1_e48_not_implies_e374 : Challenge.Track1_E48_NotImplies_E374 :=
  refute_e48_implies_e374

theorem prove_track2_bad_laver_frontier : Challenge.Track2_BadLaverFrontier :=
  ⟨badLaver_odd_not_ld,
   fun _ spec m hm => badLaver_2adic_tail_exact_ld spec m hm,
   laverA1_isShelf, laverA2_isShelf, laverA3_isShelf, laverA4_isShelf⟩

theorem prove_track3_yang_baxter_and_minimal_non_medial :
    Challenge.Track3_YangBaxterAndMinimalNonMedial :=
  ⟨fun α _ => isShelf_iff_yangBaxter α,
   fun α _ => isRack_iff_bijective_yangBaxter α,
   fun α _ => isQuandle_iff_diagonal_bijective_yangBaxter α,
   fun _ B => SkewLeftBrace.ybMap_isYangBaxter B,
   nonMedialQ4_isQuandle_not_medial⟩

theorem prove_track4_finite_infinite_separation :
    Challenge.Track4_FiniteInfiniteSeparation :=
  ⟨fun _ _ hLD h316 => jezek_finite_e316_implies_3trivial hLD h316,
   fun _ S => finite_left_retraction_is_rack S,
   infinite_left_retraction_fails_right_inv,
   intDyadic_is_cancellative_spindle_not_quandle⟩

theorem prove_track5_equation677_bridge :
    Challenge.Track5_Equation677Bridge :=
  ⟨fun _ _ hLD h677 => ⟨ld_e677_implies_idempotent hLD h677, ld_e677_implies_e255 hLD h677⟩,
   fun _ _ h677 => finite_e677_left_bijective h677,
   reduction_finite_e677_to_e255,
   ⟨dihedralR5_is_ld_e677.1, dihedralR5_is_ld_e677.2.1⟩,
   ⟨alexanderF11_is_ld_e677_non_involutory.1, alexanderF11_is_ld_e677_non_involutory.2.1⟩⟩

end

end Solution
