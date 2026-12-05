module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive
public import Challenge
public import Solution
public import PalomarSolution

/-!
# Axiom Dependency Audit (`VerifyAxioms`)

Audits `#print axioms` on EVERY headline theorem across all five tracks, the
unified `410 × 410 = 168,100`-pair finite-shelf completeness theorem, the
deep zero-axiom hand proofs, Ježek's constructive finite collapse, and all
non-vacuity and adversarial refutation suites.

Every audited theorem MUST use strictly within standard `[propext, Classical.choice, Quot.sound]` (with ZERO `Classical.choice` on Tracks 1, 3, 4 and ZERO axioms `[]` on Track 3), ZERO `sorryAx`, ZERO
`Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms!
-/

#print axioms Palomar.track1_complete_finite_atlas
#print axioms Palomar.track1_e48_not_implies_e374
#print axioms Palomar.track2_bad_laver_frontier
#print axioms Palomar.track3_yang_baxter_and_minimal_non_medial
#print axioms Palomar.track4_finite_infinite_separation
#print axioms Palomar.track5_equation677_bridge

#print axioms SelfDistributive.CompleteAtlas.master_410x410_finite_complete
#print axioms SelfDistributive.CompleteAtlas.atlas_exact_pair_counts
#print axioms SelfDistributive.HardEdges.e233_implies_e4
#print axioms SelfDistributive.HardEdges.e223_implies_e311
#print axioms SelfDistributive.HardEdges.e204_implies_e22
#print axioms SelfDistributive.HardEdges.e370_implies_3trivial
#print axioms SelfDistributive.FiniteZeropotent.jezek_finite_e316_implies_3trivial
#print axioms SelfDistributive.FiniteZeropotent.jezek_finite_e367_implies_e313
#print axioms SelfDistributive.FiniteZeropotent.nonMedialQ4_isQuandle_not_medial
#print axioms SelfDistributive.BadLaver.badLaver_odd_not_ld
#print axioms SelfDistributive.BadLaver.badLaver_mod_hom
#print axioms SelfDistributive.BadLaver.badLaver_2adic_tail_exact_ld
#print axioms SelfDistributive.BadLaver.laverA4_isShelf
#print axioms SelfDistributive.isShelf_iff_yangBaxter
#print axioms SelfDistributive.isQuandle_iff_diagonal_bijective_yangBaxter
#print axioms SelfDistributive.SkewLeftBrace.ybMap_isYangBaxter
#print axioms SelfDistributive.Equation677.ld_e677_implies_idempotent
#print axioms SelfDistributive.Equation677.ld_e677_implies_e255
#print axioms SelfDistributive.Equation677.reduction_finite_e677_to_e255
#print axioms SelfDistributive.NonVacuity.nonvacuity_track1_m_e48_n9
#print axioms SelfDistributive.NonVacuity.nonvacuity_track5_e677
#print axioms SelfDistributive.AdversarialTests.refute_e48_implies_e374
#print axioms SelfDistributive.AdversarialTests.refute_ld_implies_rd
#print axioms SelfDistributive.AdversarialTests.refute_e367_implies_e40

-- Sovereign Upstream Bridge Theorems (mo-321773: Bad Laver first-row periods)
#print axioms SelfDistributive.MO321773Bridge.omaOp_eq_badLaver_succ
#print axioms SelfDistributive.MO321773Bridge.badLaver_period_dvd_of_rowComplete
#print axioms SelfDistributive.MO321773Bridge.mo321773_period_even_of_mult4
#print axioms SelfDistributive.MO321773Bridge.mo321773_period_dvd4_of_mult8
#print axioms SelfDistributive.MO321773Bridge.period1_n71
#print axioms SelfDistributive.MO321773Bridge.mo321773_odd_and_dyadic_bounds
