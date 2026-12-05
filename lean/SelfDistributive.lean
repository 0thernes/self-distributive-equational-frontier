module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Core
public import SelfDistributive.Equation677
public import SelfDistributive.BadLaver
public import SelfDistributive.HardEdges
public import SelfDistributive.FiniteZeropotent
public import SelfDistributive.Equations
public import SelfDistributive.Models
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3
public import SelfDistributive.ClassEquiv
public import SelfDistributive.QuotientMatrix.Shard00
public import SelfDistributive.QuotientMatrix.Shard01
public import SelfDistributive.QuotientMatrix.Shard02
public import SelfDistributive.QuotientMatrix.Shard03
public import SelfDistributive.QuotientMatrix.Shard04
public import SelfDistributive.QuotientMatrix.Shard05
public import SelfDistributive.QuotientMatrix.Shard06
public import SelfDistributive.QuotientMatrix.Shard07
public import SelfDistributive.QuotientMatrix.Shard08
public import SelfDistributive.QuotientMatrix.Shard09
public import SelfDistributive.QuotientMatrix.Shard10
public import SelfDistributive.QuotientMatrix.Shard11
public import SelfDistributive.QuotientMatrix.Shard12
public import SelfDistributive.QuotientMatrix.Shard13
public import SelfDistributive.QuotientMatrix.Shard14
public import SelfDistributive.QuotientMatrix.Shard15
public import SelfDistributive.QuotientMatrix.Dispatch0
public import SelfDistributive.QuotientMatrix.Dispatch1
public import SelfDistributive.QuotientMatrix.Dispatch2
public import SelfDistributive.QuotientMatrix.Dispatch3
public import SelfDistributive.QuotientMatrix.Dispatch4
public import SelfDistributive.QuotientMatrix.Dispatch5
public import SelfDistributive.QuotientMatrix.Dispatch6
public import SelfDistributive.QuotientMatrix.Dispatch7
public import SelfDistributive.CompleteAtlas
public import SelfDistributive.NonVacuity
public import SelfDistributive.AdversarialTests
public import SelfDistributive.MO321773Bridge

/-!
# The Chiral Self-Distributive Equational Universe (`SelfDistributive`)

Root library aggregator uniting all five interlocked self-distributive tracks:
- Track 1: Exhaustive `410 × 410 = 168,100`-pair chiral order-<=3 finite-shelf atlas
  (`104` finite equivalence classes, `10,816` named quotient theorems, `855` atomic edge
  proofs, `36` irreducible finite shelf countermodels up to order `9`).
- Track 2: Classical Laver tables `A_1..A_4` and Bad Laver tables `S_n` (all-odd refutation,
  period-complete divisibility homomorphism, universal 2-adic exact-LD tail transfer
  `f(m * 2^k) ≥ 2 / m`).
- Track 3: Set-theoretic Quantum Yang–Baxter biconditionals (`IsShelf ↔ QYBE`,
  `IsRack ↔ bijective QYBE`, `IsQuandle ↔ diagonal bijective QYBE`), Guarnieri–Vendramin
  `SkewLeftBrace.ybMap_isYangBaxter`, and minimal order-4 non-medial quandle.
- Track 4: Finite-vs-infinite separation (constructive zero-axiom Pigeonhole,
  generalized Ježek finite zeropotent 3-triviality `E316/E367 ⟹_fin E320/E313`,
  left-retraction shelf and left-cancellative spindle infinite countermodels).
- Track 5: Sovereign bridge to `FormalConjectures/Other/EquationalTheories_677_255.lean`
  (`LD + E677 ⟹ IsIdempotent ∧ E255`, unrestricted finite `E677` structural reduction,
  and non-vacuity quandles `dihedralR5` & `alexanderF11`).
-/
