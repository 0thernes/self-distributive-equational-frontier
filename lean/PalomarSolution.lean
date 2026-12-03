module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import Solution

/-!
# Palomar Verified Solutions (`PalomarSolution`)

Zero-`sorry`, standard-axiom (`[propext, Classical.choice, Quot.sound]`, zero `Classical.choice` on Tracks 1, 3, 4) proofs matching `PalomarChallenge.lean`
verbatim, included in `defaultTargets`.
-/

namespace Palomar

@[expose] public section

theorem track1_complete_finite_atlas : Challenge.Track1_CompleteFiniteAtlas :=
  Solution.prove_track1_complete_finite_atlas

theorem track1_e48_not_implies_e374 : Challenge.Track1_E48_NotImplies_E374 :=
  Solution.prove_track1_e48_not_implies_e374

theorem track2_bad_laver_frontier : Challenge.Track2_BadLaverFrontier :=
  Solution.prove_track2_bad_laver_frontier

theorem track3_yang_baxter_and_minimal_non_medial :
    Challenge.Track3_YangBaxterAndMinimalNonMedial :=
  Solution.prove_track3_yang_baxter_and_minimal_non_medial

theorem track4_finite_infinite_separation :
    Challenge.Track4_FiniteInfiniteSeparation :=
  Solution.prove_track4_finite_infinite_separation

theorem track5_equation677_bridge : Challenge.Track5_Equation677Bridge :=
  Solution.prove_track5_equation677_bridge

end

end Palomar
