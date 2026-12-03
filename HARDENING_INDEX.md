<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Hardening Index & Table of Contents (`1,000` Non-Redundant Passes)

This index enumerates all **1,000** distinct, non-redundant hardening checks (`H0001`–`H1000`) executed across **3 full cycles** by [`scripts/harden_3x1000.py`](scripts/harden_3x1000.py). Every check carries an explicit Build Standard v1.2.0 R7 finding class (`bug`, `error`, `issue`, `problem`, `concern`, `dilemma`, `conflict`, `gap`, `hole`, `blindspot`).

## Table of Contents (10 Domains × 100 Checks)

| Domain | Range | Count | Scope |
|---:|---|---:|---|
| 1 | `H0001`–`H0100` | 100 | [Lean 4.35.0 Formalization & Palomar Integrity](#domain-1-lean-4-35-0-formalization-palomar-integrity) |
| 2 | `H0101`–`H0200` | 100 | [Chiral 410x410 LD Atlas & Irreducible Shelf Basis](#domain-2-chiral-410x410-ld-atlas-irreducible-shelf-basis) |
| 3 | `H0201`–`H0300` | 100 | [Bad Laver Exact-LD Spectrum (n=1..96) & 2-Adic Bands](#domain-3-bad-laver-exact-ld-spectrum-n-1-96-2-adic-bands) |
| 4 | `H0301`–`H0400` | 100 | [QYBE, Skew Left Braces, nonMedialQ4, Jezek-Dehornoy & E677](#domain-4-qybe-skew-left-braces-nonmedialq4-jezek-dehornoy-e677) |
| 5 | `H0401`–`H0500` | 100 | [Six-Kernel Verification, Axiom Discipline & Tamper Gate](#domain-5-six-kernel-verification-axiom-discipline-tamper-gate) |
| 6 | `H0501`–`H0600` | 100 | [Polyglot Native & Reference Differential Verification](#domain-6-polyglot-native-reference-differential-verification) |
| 7 | `H0601`–`H0700` | 100 | [Classical Quantum-Information Stack (Moonlab, QGTL, QRNG)](#domain-7-classical-quantum-information-stack-moonlab-qgtl-qrng) |
| 8 | `H0701`–`H0800` | 100 | [AMS-LaTeX Manuscript, Verified Citations & Frozen Dist](#domain-8-ams-latex-manuscript-verified-citations-frozen-dist) |
| 9 | `H0801`–`H0900` | 100 | [Interactive WCAG 2.2 AA Site, SVGs & Link Integrity](#domain-9-interactive-wcag-2-2-aa-site-svgs-link-integrity) |
| 10 | `H0901`–`H1000` | 100 | [Build Standard v1.2.0, Legal Hygiene & Cryptographic Integrity](#domain-10-build-standard-v1-2-0-legal-hygiene-cryptographic-integrity) |

## Domain 1: Lean 4.35.0 Formalization & Palomar Integrity

| ID | R7 Class | Check Description |
|---|---|---|
| `H0001` | `error` | Lean module hygiene & Palomar cap: lean/Challenge.lean |
| `H0002` | `error` | Lean module hygiene & Palomar cap: lean/PalomarChallenge.lean |
| `H0003` | `error` | Lean module hygiene & Palomar cap: lean/PalomarSolution.lean |
| `H0004` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive.lean |
| `H0005` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/AdversarialTests.lean |
| `H0006` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/AtomicEdges/Shard0.lean |
| `H0007` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/AtomicEdges/Shard1.lean |
| `H0008` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/AtomicEdges/Shard2.lean |
| `H0009` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/AtomicEdges/Shard3.lean |
| `H0010` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/BadLaver.lean |
| `H0011` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/ClassEquiv.lean |
| `H0012` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/CompleteAtlas.lean |
| `H0013` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/Core.lean |
| `H0014` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/Equation677.lean |
| `H0015` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/Equations.lean |
| `H0016` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/FiniteZeropotent.lean |
| `H0017` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/HardEdges.lean |
| `H0018` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/Models.lean |
| `H0019` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/NonVacuity.lean |
| `H0020` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Dispatch0.lean |
| `H0021` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Dispatch1.lean |
| `H0022` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Dispatch2.lean |
| `H0023` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Dispatch3.lean |
| `H0024` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Dispatch4.lean |
| `H0025` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Dispatch5.lean |
| `H0026` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Dispatch6.lean |
| `H0027` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Dispatch7.lean |
| `H0028` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard00.lean |
| `H0029` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard01.lean |
| `H0030` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard02.lean |
| `H0031` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard03.lean |
| `H0032` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard04.lean |
| `H0033` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard05.lean |
| `H0034` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard06.lean |
| `H0035` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard07.lean |
| `H0036` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard08.lean |
| `H0037` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard09.lean |
| `H0038` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard10.lean |
| `H0039` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard11.lean |
| `H0040` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard12.lean |
| `H0041` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard13.lean |
| `H0042` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard14.lean |
| `H0043` | `error` | Lean module hygiene & Palomar cap: lean/SelfDistributive/QuotientMatrix/Shard15.lean |
| `H0044` | `error` | Lean module hygiene & Palomar cap: lean/Solution.lean |
| `H0045` | `error` | Lean module hygiene & Palomar cap: lean/VerifyAxioms.lean |
| `H0046` | `gap` | QuotientMatrix Shard00 exact 728 unique theorems |
| `H0047` | `gap` | QuotientMatrix Shard01 exact 728 unique theorems |
| `H0048` | `gap` | QuotientMatrix Shard02 exact 728 unique theorems |
| `H0049` | `gap` | QuotientMatrix Shard03 exact 728 unique theorems |
| `H0050` | `gap` | QuotientMatrix Shard04 exact 728 unique theorems |
| `H0051` | `gap` | QuotientMatrix Shard05 exact 728 unique theorems |
| `H0052` | `gap` | QuotientMatrix Shard06 exact 728 unique theorems |
| `H0053` | `gap` | QuotientMatrix Shard07 exact 728 unique theorems |
| `H0054` | `gap` | QuotientMatrix Shard08 exact 624 unique theorems |
| `H0055` | `gap` | QuotientMatrix Shard09 exact 624 unique theorems |
| `H0056` | `gap` | QuotientMatrix Shard10 exact 624 unique theorems |
| `H0057` | `gap` | QuotientMatrix Shard11 exact 624 unique theorems |
| `H0058` | `gap` | QuotientMatrix Shard12 exact 624 unique theorems |
| `H0059` | `gap` | QuotientMatrix Shard13 exact 624 unique theorems |
| `H0060` | `gap` | QuotientMatrix Shard14 exact 624 unique theorems |
| `H0061` | `gap` | QuotientMatrix Shard15 exact 624 unique theorems |
| `H0062` | `hole` | QuotientMatrix Dispatch0 balanced tree integrity |
| `H0063` | `hole` | QuotientMatrix Dispatch1 balanced tree integrity |
| `H0064` | `hole` | QuotientMatrix Dispatch2 balanced tree integrity |
| `H0065` | `hole` | QuotientMatrix Dispatch3 balanced tree integrity |
| `H0066` | `hole` | QuotientMatrix Dispatch4 balanced tree integrity |
| `H0067` | `hole` | QuotientMatrix Dispatch5 balanced tree integrity |
| `H0068` | `hole` | QuotientMatrix Dispatch6 balanced tree integrity |
| `H0069` | `hole` | QuotientMatrix Dispatch7 balanced tree integrity |
| `H0070` | `gap` | AtomicEdges Shard0 proof count & syntax |
| `H0071` | `gap` | AtomicEdges Shard1 proof count & syntax |
| `H0072` | `gap` | AtomicEdges Shard2 proof count & syntax |
| `H0073` | `gap` | AtomicEdges Shard3 proof count & syntax |
| `H0074` | `gap` | AtomicEdges (853 general) + FiniteZeropotent (2 finite Jezek) = 855 irreducible edges |
| `H0075` | `gap` | QuotientMatrix exact sum of 10,816 (104x104) theorems |
| `H0076` | `conflict` | Global Lean named theorem inventory matches exact 12,733 |
| `H0077` | `issue` | lean-toolchain pinned strictly to leanprover/lean4:v4.35.0 |
| `H0078` | `concern` | lakefile.toml enforces autoImplicit = false |
| `H0079` | `conflict` | lakefile.toml excludes PalomarChallenge from defaultTargets |
| `H0080` | `concern` | lean/Challenge.lean stays under 120-line human auditability budget |
| `H0081` | `gap` | lean/comparator.json declares PalomarChallenge and PalomarSolution |
| `H0082` | `conflict` | PalomarChallenge.lean and PalomarSolution.lean match all 6 theorem names |
| `H0083` | `gap` | PalomarChallenge.lean contains exactly 6 ':= by sorry' stubs (and only there) |
| `H0084` | `hole` | VerifyAxioms.lean audits exactly 30 #print axioms statements |
| `H0085` | `gap` | NonVacuity.lean provides 5 concrete per-track witness theorems |
| `H0086` | `hole` | AdversarialTests.lean proves explicit negative separation counterexamples |
| `H0087` | `gap` | Core.lean contains QYBE biconditional and SkewLeftBrace theorem |
| `H0088` | `gap` | Equation677.lean proves ld_e677_implies_idempotent, ld_e677_implies_e255 & reduction |
| `H0089` | `gap` | BadLaver.lean formalizes A_1..A_4, odd failure, mod hom & 2-adic tail theorem |
| `H0090` | `gap` | HardEdges.lean proves all 13 zero-axiom deep equational edges |
| `H0091` | `gap` | FiniteZeropotent.lean proves constructive fin_pigeonhole_lt, Jezek & nonMedialQ4 |
| `H0092` | `gap` | Equations.lean defines all 410 chiral equations Eq0..Eq409 |
| `H0093` | `gap` | ClassEquiv.lean collapses all 410 equations into 104 canonical representatives (411 theorems) |
| `H0094` | `gap` | CompleteAtlas.lean proves master_410x410_finite_complete & atlas_exact_pair_counts |
| `H0095` | `blindspot` | Models.lean defines all 36 irreducible shelves model0..model35 |
| `H0096` | `concern` | lean/lake-manifest.json declares zero external Mathlib dependencies |
| `H0097` | `issue` | SelfDistributive.lean root barrel exports all submodules |
| `H0098` | `issue` | Solution.lean re-exports master frontier theorems matching Challenge.lean |
| `H0099` | `bug` | All 43 default Lean .olean artifacts exist from clean lake build --wfail |
| `H0100` | `concern` | Zero Lean files use Classical.em or by_cases inside constructive FiniteZeropotent |

## Domain 2: Chiral 410x410 LD Atlas & Irreducible Shelf Basis

| ID | R7 Class | Check Description |
|---|---|---|
| `H0101` | `bug` | Irreducible shelf M00 (exact_n2_0, n=2) LD & non-redundancy |
| `H0102` | `bug` | Irreducible shelf M01 (exact_n2_1, n=2) LD & non-redundancy |
| `H0103` | `bug` | Irreducible shelf M02 (exact_n2_2, n=2) LD & non-redundancy |
| `H0104` | `bug` | Irreducible shelf M03 (exact_n2_3, n=2) LD & non-redundancy |
| `H0105` | `bug` | Irreducible shelf M04 (exact_n2_4, n=2) LD & non-redundancy |
| `H0106` | `bug` | Irreducible shelf M05 (exact_n2_6, n=2) LD & non-redundancy |
| `H0107` | `bug` | Irreducible shelf M06 (exact_n3_1, n=3) LD & non-redundancy |
| `H0108` | `bug` | Irreducible shelf M07 (exact_n3_129, n=3) LD & non-redundancy |
| `H0109` | `bug` | Irreducible shelf M08 (exact_n3_175, n=3) LD & non-redundancy |
| `H0110` | `bug` | Irreducible shelf M09 (exact_n3_25, n=3) LD & non-redundancy |
| `H0111` | `bug` | Irreducible shelf M10 (exact_n3_36, n=3) LD & non-redundancy |
| `H0112` | `bug` | Irreducible shelf M11 (exact_n3_4, n=3) LD & non-redundancy |
| `H0113` | `bug` | Irreducible shelf M12 (exact_n3_41, n=3) LD & non-redundancy |
| `H0114` | `bug` | Irreducible shelf M13 (exact_n3_55, n=3) LD & non-redundancy |
| `H0115` | `bug` | Irreducible shelf M14 (exact_n3_77, n=3) LD & non-redundancy |
| `H0116` | `bug` | Irreducible shelf M15 (exact_n3_95, n=3) LD & non-redundancy |
| `H0117` | `bug` | Irreducible shelf M16 (laver_A2, n=4) LD & non-redundancy |
| `H0118` | `bug` | Irreducible shelf M17 (sat_n4_E237_not_E394, n=4) LD & non-redundancy |
| `H0119` | `bug` | Irreducible shelf M18 (sat_n4_E362_not_E37, n=4) LD & non-redundancy |
| `H0120` | `bug` | Irreducible shelf M19 (sat_n4_E378_not_E37, n=4) LD & non-redundancy |
| `H0121` | `bug` | Irreducible shelf M20 (sat_n4_E47_not_E101, n=4) LD & non-redundancy |
| `H0122` | `bug` | Irreducible shelf M21 (tetra_Q4, n=4) LD & non-redundancy |
| `H0123` | `bug` | Irreducible shelf M22 (aff_m5_a2_b4_c0, n=5) LD & non-redundancy |
| `H0124` | `bug` | Irreducible shelf M23 (aff_m5_a3_b3_c0, n=5) LD & non-redundancy |
| `H0125` | `bug` | Irreducible shelf M24 (aff_m5_a4_b2_c0, n=5) LD & non-redundancy |
| `H0126` | `bug` | Irreducible shelf M25 (sat_n5_E103_not_E374, n=5) LD & non-redundancy |
| `H0127` | `bug` | Irreducible shelf M26 (sat_n5_E230_not_E210, n=5) LD & non-redundancy |
| `H0128` | `bug` | Irreducible shelf M27 (sat_n5_E27_not_E237, n=5) LD & non-redundancy |
| `H0129` | `bug` | Irreducible shelf M28 (sat_n5_E371_not_E365, n=5) LD & non-redundancy |
| `H0130` | `bug` | Irreducible shelf M29 (sat_n6_E100_not_E374, n=6) LD & non-redundancy |
| `H0131` | `bug` | Irreducible shelf M30 (aff_m7_a2_b6_c0, n=7) LD & non-redundancy |
| `H0132` | `bug` | Irreducible shelf M31 (aff_m7_a4_b4_c0, n=7) LD & non-redundancy |
| `H0133` | `bug` | Irreducible shelf M32 (aff_m7_a6_b2_c0, n=7) LD & non-redundancy |
| `H0134` | `bug` | Irreducible shelf M33 (aff_m8_a2_b7_c0, n=8) LD & non-redundancy |
| `H0135` | `bug` | Irreducible shelf M34 (aff_m8_a3_b6_c0, n=8) LD & non-redundancy |
| `H0136` | `bug` | Irreducible shelf M35 (cadical_e48_not_e374_n9, n=9) LD & non-redundancy |
| `H0137` | `conflict` | Irreducible shelf M00 JSON-vs-Lean table parity |
| `H0138` | `conflict` | Irreducible shelf M01 JSON-vs-Lean table parity |
| `H0139` | `conflict` | Irreducible shelf M02 JSON-vs-Lean table parity |
| `H0140` | `conflict` | Irreducible shelf M03 JSON-vs-Lean table parity |
| `H0141` | `conflict` | Irreducible shelf M04 JSON-vs-Lean table parity |
| `H0142` | `conflict` | Irreducible shelf M05 JSON-vs-Lean table parity |
| `H0143` | `conflict` | Irreducible shelf M06 JSON-vs-Lean table parity |
| `H0144` | `conflict` | Irreducible shelf M07 JSON-vs-Lean table parity |
| `H0145` | `conflict` | Irreducible shelf M08 JSON-vs-Lean table parity |
| `H0146` | `conflict` | Irreducible shelf M09 JSON-vs-Lean table parity |
| `H0147` | `conflict` | Irreducible shelf M10 JSON-vs-Lean table parity |
| `H0148` | `conflict` | Irreducible shelf M11 JSON-vs-Lean table parity |
| `H0149` | `conflict` | Irreducible shelf M12 JSON-vs-Lean table parity |
| `H0150` | `conflict` | Irreducible shelf M13 JSON-vs-Lean table parity |
| `H0151` | `conflict` | Irreducible shelf M14 JSON-vs-Lean table parity |
| `H0152` | `conflict` | Irreducible shelf M15 JSON-vs-Lean table parity |
| `H0153` | `conflict` | Irreducible shelf M16 JSON-vs-Lean table parity |
| `H0154` | `conflict` | Irreducible shelf M17 JSON-vs-Lean table parity |
| `H0155` | `conflict` | Irreducible shelf M18 JSON-vs-Lean table parity |
| `H0156` | `conflict` | Irreducible shelf M19 JSON-vs-Lean table parity |
| `H0157` | `conflict` | Irreducible shelf M20 JSON-vs-Lean table parity |
| `H0158` | `conflict` | Irreducible shelf M21 JSON-vs-Lean table parity |
| `H0159` | `conflict` | Irreducible shelf M22 JSON-vs-Lean table parity |
| `H0160` | `conflict` | Irreducible shelf M23 JSON-vs-Lean table parity |
| `H0161` | `conflict` | Irreducible shelf M24 JSON-vs-Lean table parity |
| `H0162` | `conflict` | Irreducible shelf M25 JSON-vs-Lean table parity |
| `H0163` | `conflict` | Irreducible shelf M26 JSON-vs-Lean table parity |
| `H0164` | `conflict` | Irreducible shelf M27 JSON-vs-Lean table parity |
| `H0165` | `conflict` | Irreducible shelf M28 JSON-vs-Lean table parity |
| `H0166` | `conflict` | Irreducible shelf M29 JSON-vs-Lean table parity |
| `H0167` | `conflict` | Irreducible shelf M30 JSON-vs-Lean table parity |
| `H0168` | `conflict` | Irreducible shelf M31 JSON-vs-Lean table parity |
| `H0169` | `conflict` | Irreducible shelf M32 JSON-vs-Lean table parity |
| `H0170` | `conflict` | Irreducible shelf M33 JSON-vs-Lean table parity |
| `H0171` | `conflict` | Irreducible shelf M34 JSON-vs-Lean table parity |
| `H0172` | `conflict` | Irreducible shelf M35 JSON-vs-Lean table parity |
| `H0173` | `error` | Atlas contains exactly 410 canonical order-<=3 equations |
| `H0174` | `bug` | All 410 equation IDs are contiguous 0..409 with zero duplicates |
| `H0175` | `bug` | All 410 equation strings are strictly unique |
| `H0176` | `problem` | Atlas preserves chirality (no op-reversal collapse) |
| `H0177` | `error` | Total finite-shelf implication pairs equal 410^2 = 168,100 |
| `H0178` | `conflict` | Exact finite-shelf TRUE pairs equal 69,069 |
| `H0179` | `conflict` | Exact finite-shelf FALSE pairs equal 99,031 |
| `H0180` | `gap` | Zero OPEN pairs remain in the finite-shelf 410x410 atlas |
| `H0181` | `bug` | Implication relation induced by 36 models is reflexive on all 410 equations |
| `H0182` | `bug` | Quotient implication poset is strictly transitive on all 104^3 triples |
| `H0183` | `conflict` | Exact count of finite equivalence classes equals 104 |
| `H0184` | `conflict` | Exact count of general equivalence classes equals 105 |
| `H0185` | `bug` | Finite equivalence classes form an exact partition of {0..409} |
| `H0186` | `bug` | General equivalence classes form an exact partition of {0..409} |
| `H0187` | `problem` | Exact finite-vs-general class split: {313,316,320} -> {313,320} + {316} |
| `H0188` | `conflict` | Exact 243 Hasse cover edges in the 104-class finite poset |
| `H0189` | `conflict` | Exact 612 intra-class star edges (243 + 612 = 855 atomic edges) |
| `H0190` | `gap` | Atlas proof inventory covers all 855 atomic edges (816 KB + 25 BFS + hand + Jezek) |
| `H0191` | `conflict` | Irreducible model order histogram matches {2:6,3:10,4:6,5:7,6:1,7:3,8:2,9:1} |
| `H0192` | `problem` | Order-9 CaDiCaL shelf M_{48,9} satisfies LD + E48 and refutes E374 |
| `H0193` | `gap` | No finite model of order <= 8 refutes E48 -> E374 in irreducible basis |
| `H0194` | `conflict` | data/atlas_verify.tsv exists and matches 36 models + 410 equations metadata |
| `H0195` | `conflict` | Rust verifier report agrees 100% on 410/104/36/243/69069/99031/0 |
| `H0196` | `gap` | Zero NaN, null, or empty witness arrays in ld_atlas_complete.json |
| `H0197` | `problem` | All 16 finite-only pairs {316,367,368,371}x{310,313,317,320} hold in all 36 finite models |
| `H0198` | `hole` | Every Hasse cover edge (ci, cj) connects distinct valid quotient classes 0..103 |
| `H0199` | `hole` | Every within-class star edge (u, v) stays inside its finite equivalence class |
| `H0200` | `blindspot` | Total general-shelf TRUE pairs equal 69,053 (69,069 - 16) |

## Domain 3: Bad Laver Exact-LD Spectrum (n=1..96) & 2-Adic Bands

| ID | R7 Class | Check Description |
|---|---|---|
| `H0201` | `problem` | Bad Laver order n=01 exact-LD density & 2-adic bound |
| `H0202` | `problem` | Bad Laver order n=02 exact-LD density & 2-adic bound |
| `H0203` | `problem` | Bad Laver order n=03 exact-LD density & 2-adic bound |
| `H0204` | `problem` | Bad Laver order n=04 exact-LD density & 2-adic bound |
| `H0205` | `problem` | Bad Laver order n=05 exact-LD density & 2-adic bound |
| `H0206` | `problem` | Bad Laver order n=06 exact-LD density & 2-adic bound |
| `H0207` | `problem` | Bad Laver order n=07 exact-LD density & 2-adic bound |
| `H0208` | `problem` | Bad Laver order n=08 exact-LD density & 2-adic bound |
| `H0209` | `problem` | Bad Laver order n=09 exact-LD density & 2-adic bound |
| `H0210` | `problem` | Bad Laver order n=10 exact-LD density & 2-adic bound |
| `H0211` | `problem` | Bad Laver order n=11 exact-LD density & 2-adic bound |
| `H0212` | `problem` | Bad Laver order n=12 exact-LD density & 2-adic bound |
| `H0213` | `problem` | Bad Laver order n=13 exact-LD density & 2-adic bound |
| `H0214` | `problem` | Bad Laver order n=14 exact-LD density & 2-adic bound |
| `H0215` | `problem` | Bad Laver order n=15 exact-LD density & 2-adic bound |
| `H0216` | `problem` | Bad Laver order n=16 exact-LD density & 2-adic bound |
| `H0217` | `problem` | Bad Laver order n=17 exact-LD density & 2-adic bound |
| `H0218` | `problem` | Bad Laver order n=18 exact-LD density & 2-adic bound |
| `H0219` | `problem` | Bad Laver order n=19 exact-LD density & 2-adic bound |
| `H0220` | `problem` | Bad Laver order n=20 exact-LD density & 2-adic bound |
| `H0221` | `problem` | Bad Laver order n=21 exact-LD density & 2-adic bound |
| `H0222` | `problem` | Bad Laver order n=22 exact-LD density & 2-adic bound |
| `H0223` | `problem` | Bad Laver order n=23 exact-LD density & 2-adic bound |
| `H0224` | `problem` | Bad Laver order n=24 exact-LD density & 2-adic bound |
| `H0225` | `problem` | Bad Laver order n=25 exact-LD density & 2-adic bound |
| `H0226` | `problem` | Bad Laver order n=26 exact-LD density & 2-adic bound |
| `H0227` | `problem` | Bad Laver order n=27 exact-LD density & 2-adic bound |
| `H0228` | `problem` | Bad Laver order n=28 exact-LD density & 2-adic bound |
| `H0229` | `problem` | Bad Laver order n=29 exact-LD density & 2-adic bound |
| `H0230` | `problem` | Bad Laver order n=30 exact-LD density & 2-adic bound |
| `H0231` | `problem` | Bad Laver order n=31 exact-LD density & 2-adic bound |
| `H0232` | `problem` | Bad Laver order n=32 exact-LD density & 2-adic bound |
| `H0233` | `problem` | Bad Laver order n=33 exact-LD density & 2-adic bound |
| `H0234` | `problem` | Bad Laver order n=34 exact-LD density & 2-adic bound |
| `H0235` | `problem` | Bad Laver order n=35 exact-LD density & 2-adic bound |
| `H0236` | `problem` | Bad Laver order n=36 exact-LD density & 2-adic bound |
| `H0237` | `problem` | Bad Laver order n=37 exact-LD density & 2-adic bound |
| `H0238` | `problem` | Bad Laver order n=38 exact-LD density & 2-adic bound |
| `H0239` | `problem` | Bad Laver order n=39 exact-LD density & 2-adic bound |
| `H0240` | `problem` | Bad Laver order n=40 exact-LD density & 2-adic bound |
| `H0241` | `problem` | Bad Laver order n=41 exact-LD density & 2-adic bound |
| `H0242` | `problem` | Bad Laver order n=42 exact-LD density & 2-adic bound |
| `H0243` | `problem` | Bad Laver order n=43 exact-LD density & 2-adic bound |
| `H0244` | `problem` | Bad Laver order n=44 exact-LD density & 2-adic bound |
| `H0245` | `problem` | Bad Laver order n=45 exact-LD density & 2-adic bound |
| `H0246` | `problem` | Bad Laver order n=46 exact-LD density & 2-adic bound |
| `H0247` | `problem` | Bad Laver order n=47 exact-LD density & 2-adic bound |
| `H0248` | `problem` | Bad Laver order n=48 exact-LD density & 2-adic bound |
| `H0249` | `problem` | Bad Laver order n=49 exact-LD density & 2-adic bound |
| `H0250` | `problem` | Bad Laver order n=50 exact-LD density & 2-adic bound |
| `H0251` | `problem` | Bad Laver order n=51 exact-LD density & 2-adic bound |
| `H0252` | `problem` | Bad Laver order n=52 exact-LD density & 2-adic bound |
| `H0253` | `problem` | Bad Laver order n=53 exact-LD density & 2-adic bound |
| `H0254` | `problem` | Bad Laver order n=54 exact-LD density & 2-adic bound |
| `H0255` | `problem` | Bad Laver order n=55 exact-LD density & 2-adic bound |
| `H0256` | `problem` | Bad Laver order n=56 exact-LD density & 2-adic bound |
| `H0257` | `problem` | Bad Laver order n=57 exact-LD density & 2-adic bound |
| `H0258` | `problem` | Bad Laver order n=58 exact-LD density & 2-adic bound |
| `H0259` | `problem` | Bad Laver order n=59 exact-LD density & 2-adic bound |
| `H0260` | `problem` | Bad Laver order n=60 exact-LD density & 2-adic bound |
| `H0261` | `problem` | Bad Laver order n=61 exact-LD density & 2-adic bound |
| `H0262` | `problem` | Bad Laver order n=62 exact-LD density & 2-adic bound |
| `H0263` | `problem` | Bad Laver order n=63 exact-LD density & 2-adic bound |
| `H0264` | `problem` | Bad Laver order n=64 exact-LD density & 2-adic bound |
| `H0265` | `problem` | Bad Laver order n=65 exact-LD density & 2-adic bound |
| `H0266` | `problem` | Bad Laver order n=66 exact-LD density & 2-adic bound |
| `H0267` | `problem` | Bad Laver order n=67 exact-LD density & 2-adic bound |
| `H0268` | `problem` | Bad Laver order n=68 exact-LD density & 2-adic bound |
| `H0269` | `problem` | Bad Laver order n=69 exact-LD density & 2-adic bound |
| `H0270` | `problem` | Bad Laver order n=70 exact-LD density & 2-adic bound |
| `H0271` | `problem` | Bad Laver order n=71 exact-LD density & 2-adic bound |
| `H0272` | `problem` | Bad Laver order n=72 exact-LD density & 2-adic bound |
| `H0273` | `problem` | Bad Laver order n=73 exact-LD density & 2-adic bound |
| `H0274` | `problem` | Bad Laver order n=74 exact-LD density & 2-adic bound |
| `H0275` | `problem` | Bad Laver order n=75 exact-LD density & 2-adic bound |
| `H0276` | `problem` | Bad Laver order n=76 exact-LD density & 2-adic bound |
| `H0277` | `problem` | Bad Laver order n=77 exact-LD density & 2-adic bound |
| `H0278` | `problem` | Bad Laver order n=78 exact-LD density & 2-adic bound |
| `H0279` | `problem` | Bad Laver order n=79 exact-LD density & 2-adic bound |
| `H0280` | `problem` | Bad Laver order n=80 exact-LD density & 2-adic bound |
| `H0281` | `problem` | Bad Laver order n=81 exact-LD density & 2-adic bound |
| `H0282` | `problem` | Bad Laver order n=82 exact-LD density & 2-adic bound |
| `H0283` | `problem` | Bad Laver order n=83 exact-LD density & 2-adic bound |
| `H0284` | `problem` | Bad Laver order n=84 exact-LD density & 2-adic bound |
| `H0285` | `problem` | Bad Laver order n=85 exact-LD density & 2-adic bound |
| `H0286` | `problem` | Bad Laver order n=86 exact-LD density & 2-adic bound |
| `H0287` | `problem` | Bad Laver order n=87 exact-LD density & 2-adic bound |
| `H0288` | `problem` | Bad Laver order n=88 exact-LD density & 2-adic bound |
| `H0289` | `problem` | Bad Laver order n=89 exact-LD density & 2-adic bound |
| `H0290` | `problem` | Bad Laver order n=90 exact-LD density & 2-adic bound |
| `H0291` | `problem` | Bad Laver order n=91 exact-LD density & 2-adic bound |
| `H0292` | `problem` | Bad Laver order n=92 exact-LD density & 2-adic bound |
| `H0293` | `problem` | Bad Laver order n=93 exact-LD density & 2-adic bound |
| `H0294` | `problem` | Bad Laver order n=94 exact-LD density & 2-adic bound |
| `H0295` | `problem` | Bad Laver order n=95 exact-LD density & 2-adic bound |
| `H0296` | `problem` | Bad Laver order n=96 exact-LD density & 2-adic bound |
| `H0297` | `bug` | Bad Laver S_3 concrete odd counterexample fails LD at (n-3,n-1,0) = (0,2,0) |
| `H0298` | `conflict` | Paper data files laver_{pow2,band3,odd,even}.dat partition all 96 orders |
| `H0299` | `conflict` | docs/site/atlas_data.js embeds all 96 Bad Laver spectrum entries |
| `H0300` | `gap` | Bad Laver spectrum range in Rust report spans exactly [1, 96] |

## Domain 4: QYBE, Skew Left Braces, nonMedialQ4, Jezek-Dehornoy & E677

| ID | R7 Class | Check Description |
|---|---|---|
| `H0301` | `bug` | nonMedialQ4 satisfies left self-distributivity on all 64 triples |
| `H0302` | `bug` | nonMedialQ4 satisfies idempotency x*x = x on all 4 elements |
| `H0303` | `bug` | nonMedialQ4 left translations L_x are bijections (quandle axiom) |
| `H0304` | `problem` | nonMedialQ4 violates mediality at (0,2,1,3): (0*2)*(1*3)=3 != 0=(0*1)*(2*3) |
| `H0305` | `bug` | nonMedialQ4 is an involutory kei (L_x^2 = id on all 16 pairs) |
| `H0306` | `bug` | nonMedialQ4 braid map R(x,y)=(x*y,x) solves QYBE on all 64 triples |
| `H0307` | `bug` | nonMedialQ4 braid map R is strictly bijective on 16 pairs |
| `H0308` | `problem` | Exhaustive check: every order-3 quandle is medial (nonMedialQ4 n=4 minimal) |
| `H0309` | `conflict` | nonMedialQ4 present and verified in Lean FiniteZeropotent.lean |
| `H0310` | `conflict` | nonMedialQ4 present and verified in Python reference/oracle.py |
| `H0311` | `conflict` | nonMedialQ4 present and verified in Rust src/lib.rs |
| `H0312` | `conflict` | nonMedialQ4 present and verified in Zig verify_sd.zig |
| `H0313` | `conflict` | nonMedialQ4 present and verified in ISO C11 verify_sd.c |
| `H0314` | `conflict` | nonMedialQ4 present and verified in C++20 verify_sd.cpp |
| `H0315` | `conflict` | nonMedialQ4 present and verified in x86-64 ASM harness test_asm.c |
| `H0316` | `conflict` | nonMedialQ4 present and verified in Eshkol sd_frontier.esk |
| `H0317` | `conflict` | nonMedialQ4 present and verified in Moonlab stack/sd_moonlab.cjs |
| `H0318` | `conflict` | nonMedialQ4 present and verified in QGTL stack/sd_qgtl.c |
| `H0319` | `concern` | nonMedialQ4 decomposes into fixed orbit {1} and dihedral R_3 orbit {0,2,3} |
| `H0320` | `concern` | nonMedialQ4 orbit {0,2,3} has transitive dihedral action |
| `H0321` | `concern` | nonMedialQ4 left translations on {0,2,3} are 3 distinct transpositions |
| `H0322` | `concern` | nonMedialQ4 Rust report flag verified true |
| `H0323` | `concern` | nonMedialQ4 Moonlab 6-qubit QYBE report verified true |
| `H0324` | `concern` | nonMedialQ4 QGTL orthogonal ray report verified true |
| `H0325` | `concern` | nonMedialQ4 explicitly proved with zero axioms [] in Lean |
| `H0326` | `bug` | dihedralR5 (order 5) satisfies LD on all 125 triples |
| `H0327` | `bug` | dihedralR5 satisfies E677 on all 25 pairs |
| `H0328` | `bug` | dihedralR5 is idempotent & satisfies E255 x = ((x*x)*x)*x |
| `H0329` | `bug` | dihedralR5 is an involutory kei (x*(x*y) = y) |
| `H0330` | `bug` | alexanderF11 (10x+2y mod 11) satisfies LD on all 1,331 triples |
| `H0331` | `bug` | alexanderF11 satisfies E677 on all 121 pairs |
| `H0332` | `bug` | alexanderF11 is idempotent & satisfies E255 x = ((x*x)*x)*x |
| `H0333` | `problem` | alexanderF11 is strictly NON-involutory (0*(0*1) = 4 != 1) |
| `H0334` | `bug` | alexanderF11 left translations are bijections (order-11 quandle) |
| `H0335` | `conflict` | Rust report confirms R5 and F11 E677 witnesses |
| `H0336` | `gap` | Lean proves ld_e677_implies_idempotent with ZERO axioms [] |
| `H0337` | `gap` | Lean proves ld_e677_implies_e255 with ZERO axioms [] |
| `H0338` | `dilemma` | README.md explicitly marks unrestricted E677 => E255 as OPEN |
| `H0339` | `concern` | README.md cites CaDiCaL n=2..6 UNSAT boundary without overclaiming |
| `H0340` | `dilemma` | CLAIMS.md explicitly marks unrestricted E677 => E255 as OPEN |
| `H0341` | `concern` | CLAIMS.md cites CaDiCaL n=2..6 UNSAT boundary without overclaiming |
| `H0342` | `dilemma` | LIMITATIONS.md explicitly marks unrestricted E677 => E255 as OPEN |
| `H0343` | `concern` | LIMITATIONS.md cites CaDiCaL n=2..6 UNSAT boundary without overclaiming |
| `H0344` | `dilemma` | paper/main.tex explicitly marks unrestricted E677 => E255 as OPEN |
| `H0345` | `concern` | paper/main.tex cites CaDiCaL n=2..6 UNSAT boundary without overclaiming |
| `H0346` | `blindspot` | No document claims unrestricted finite E677 => E255 is solved without LD |
| `H0347` | `gap` | Equation677.lean defines exact E255 x = ((x ▷ x) ▷ x) ▷ x matching paper/main.tex |
| `H0348` | `gap` | Equation677.lean proves non-vacuity of LD + E677 via R5 and F11 |
| `H0349` | `concern` | dihedralR5 verified in Python tests/test_all.py |
| `H0350` | `concern` | alexanderF11 verified in C11, Zig, and Rust verifiers |
| `H0351` | `gap` | Core.lean defines IsShelf |
| `H0352` | `gap` | Core.lean defines IsRack |
| `H0353` | `gap` | Core.lean defines IsQuandle |
| `H0354` | `gap` | Core.lean defines IsMedial |
| `H0355` | `gap` | Core.lean defines IsYangBaxter |
| `H0356` | `gap` | Core.lean proves isShelf_iff_yangBaxter biconditional |
| `H0357` | `gap` | Core.lean defines SkewLeftBrace structure |
| `H0358` | `gap` | Core.lean defines SkewLeftBrace.ybMap |
| `H0359` | `gap` | Core.lean proves SkewLeftBrace.ybMap_isYangBaxter |
| `H0360` | `gap` | Core.lean proves infinite Nat-shift separation |
| `H0361` | `gap` | Core.lean proves infinite Int-dyadic separation |
| `H0362` | `hole` | NonVacuity.lean witnesses Track 1 M_{48,9} |
| `H0363` | `hole` | NonVacuity.lean witnesses Track 2 Laver A_4 |
| `H0364` | `hole` | NonVacuity.lean witnesses Track 3 QYBE & nonMedialQ4 |
| `H0365` | `hole` | NonVacuity.lean witnesses Track 4 finite zeropotent shelf |
| `H0366` | `hole` | NonVacuity.lean witnesses Track 5 R5 & F11 |
| `H0367` | `bug` | Abelian SkewLeftBrace Z/1Z satisfies QYBE |
| `H0368` | `bug` | Abelian SkewLeftBrace Z/2Z satisfies QYBE |
| `H0369` | `bug` | Abelian SkewLeftBrace Z/3Z satisfies QYBE |
| `H0370` | `bug` | Abelian SkewLeftBrace Z/4Z satisfies QYBE |
| `H0371` | `bug` | Abelian SkewLeftBrace Z/5Z satisfies QYBE |
| `H0372` | `bug` | Abelian SkewLeftBrace Z/6Z satisfies QYBE |
| `H0373` | `bug` | Abelian SkewLeftBrace Z/7Z satisfies QYBE |
| `H0374` | `bug` | Abelian SkewLeftBrace Z/8Z satisfies QYBE |
| `H0375` | `bug` | Abelian SkewLeftBrace Z/9Z satisfies QYBE |
| `H0376` | `gap` | FiniteZeropotent.lean proves fin_pigeonhole_lt constructively |
| `H0377` | `gap` | FiniteZeropotent.lean proves jezek_finite_e316_implies_3trivial |
| `H0378` | `gap` | FiniteZeropotent.lean proves jezek_finite_e367_implies_e313 |
| `H0379` | `conflict` | Track 4 Palomar theorem uses ZERO Classical.choice ([propext, Quot.sound]) |
| `H0380` | `conflict` | Zero stale Dehornoy 1998 page range '2609' anywhere in repo |
| `H0381` | `conflict` | Dehornoy (1998) exact pages 1967-1978 verified in paper/references.bib |
| `H0382` | `conflict` | Dehornoy (1998) exact pages 1967-1978 verified in lean/SelfDistributive/FiniteZeropotent.lean |
| `H0383` | `conflict` | Dehornoy (1998) exact pages 1967-1978 verified in formalization.yaml |
| `H0384` | `dilemma` | Infinite E371 status honestly labeled open in README.md |
| `H0385` | `dilemma` | Infinite E371 status honestly labeled open in CLAIMS.md |
| `H0386` | `dilemma` | Infinite E371 status honestly labeled open in LIMITATIONS.md |
| `H0387` | `dilemma` | Infinite E371 status honestly labeled open in paper/main.tex |
| `H0388` | `dilemma` | Infinite E371 status honestly labeled open in formalization.yaml |
| `H0389` | `dilemma` | Dehornoy (1998) 12 infinite refutations honestly labeled literature-cited in README.md |
| `H0390` | `dilemma` | Dehornoy (1998) 12 infinite refutations honestly labeled literature-cited in CLAIMS.md |
| `H0391` | `dilemma` | Dehornoy (1998) 12 infinite refutations honestly labeled literature-cited in LIMITATIONS.md |
| `H0392` | `dilemma` | Dehornoy (1998) 12 infinite refutations honestly labeled literature-cited in paper/main.tex |
| `H0393` | `dilemma` | Dehornoy (1998) 12 infinite refutations honestly labeled literature-cited in formalization.yaml |
| `H0394` | `problem` | Eq316 implies all 4 target equations {310,313,317,320} on finite basis |
| `H0395` | `problem` | Eq367 implies all 4 target equations {310,313,317,320} on finite basis |
| `H0396` | `problem` | Eq368 implies all 4 target equations {310,313,317,320} on finite basis |
| `H0397` | `problem` | Eq371 implies all 4 target equations {310,313,317,320} on finite basis |
| `H0398` | `bug` | Infinite Nat-shift model in Core.lean proves left retraction fails right inverse |
| `H0399` | `bug` | Infinite Int-dyadic model in Core.lean proves cancellative spindle not quandle |
| `H0400` | `concern` | tests/test_all.py explicitly verifies 104 finite vs 105 general class partition |

## Domain 5: Six-Kernel Verification, Axiom Discipline & Tamper Gate

| ID | R7 Class | Check Description |
|---|---|---|
| `H0401` | `error` | Axiom audit #01: Palomar.track1_complete_finite_atlas |
| `H0402` | `error` | Axiom audit #02: Palomar.track1_e48_not_implies_e374 |
| `H0403` | `error` | Axiom audit #03: Palomar.track2_bad_laver_frontier |
| `H0404` | `error` | Axiom audit #04: Palomar.track3_yang_baxter_and_minimal_non_medial |
| `H0405` | `error` | Axiom audit #05: Palomar.track4_finite_infinite_separation |
| `H0406` | `error` | Axiom audit #06: Palomar.track5_equation677_bridge |
| `H0407` | `error` | Axiom audit #07: SelfDistributive.CompleteAtlas.master_410x410_finite_complete |
| `H0408` | `error` | Axiom audit #08: SelfDistributive.CompleteAtlas.atlas_exact_pair_counts |
| `H0409` | `error` | Axiom audit #09: SelfDistributive.HardEdges.e233_implies_e4 |
| `H0410` | `error` | Axiom audit #10: SelfDistributive.HardEdges.e223_implies_e311 |
| `H0411` | `error` | Axiom audit #11: SelfDistributive.HardEdges.e204_implies_e22 |
| `H0412` | `error` | Axiom audit #12: SelfDistributive.HardEdges.e370_implies_3trivial |
| `H0413` | `error` | Axiom audit #13: SelfDistributive.FiniteZeropotent.jezek_finite_e316_implies_3trivial |
| `H0414` | `error` | Axiom audit #14: SelfDistributive.FiniteZeropotent.jezek_finite_e367_implies_e313 |
| `H0415` | `error` | Axiom audit #15: SelfDistributive.FiniteZeropotent.nonMedialQ4_isQuandle_not_medial |
| `H0416` | `error` | Axiom audit #16: SelfDistributive.BadLaver.badLaver_odd_not_ld |
| `H0417` | `error` | Axiom audit #17: SelfDistributive.BadLaver.badLaver_mod_hom |
| `H0418` | `error` | Axiom audit #18: SelfDistributive.BadLaver.badLaver_2adic_tail_exact_ld |
| `H0419` | `error` | Axiom audit #19: SelfDistributive.BadLaver.laverA4_isShelf |
| `H0420` | `error` | Axiom audit #20: SelfDistributive.isShelf_iff_yangBaxter |
| `H0421` | `error` | Axiom audit #21: SelfDistributive.isQuandle_iff_diagonal_bijective_yangBaxter |
| `H0422` | `error` | Axiom audit #22: SelfDistributive.SkewLeftBrace.ybMap_isYangBaxter |
| `H0423` | `error` | Axiom audit #23: SelfDistributive.Equation677.ld_e677_implies_idempotent |
| `H0424` | `error` | Axiom audit #24: SelfDistributive.Equation677.ld_e677_implies_e255 |
| `H0425` | `error` | Axiom audit #25: SelfDistributive.Equation677.reduction_finite_e677_to_e255 |
| `H0426` | `error` | Axiom audit #26: SelfDistributive.NonVacuity.nonvacuity_track1_m_e48_n9 |
| `H0427` | `error` | Axiom audit #27: SelfDistributive.NonVacuity.nonvacuity_track5_e677 |
| `H0428` | `error` | Axiom audit #28: SelfDistributive.AdversarialTests.refute_e48_implies_e374 |
| `H0429` | `error` | Axiom audit #29: SelfDistributive.AdversarialTests.refute_ld_implies_rd |
| `H0430` | `error` | Axiom audit #30: SelfDistributive.AdversarialTests.refute_e367_implies_e40 |
| `H0431` | `conflict` | README.md verbatim embeds axiom line #01 |
| `H0432` | `conflict` | README.md verbatim embeds axiom line #02 |
| `H0433` | `conflict` | README.md verbatim embeds axiom line #03 |
| `H0434` | `conflict` | README.md verbatim embeds axiom line #04 |
| `H0435` | `conflict` | README.md verbatim embeds axiom line #05 |
| `H0436` | `conflict` | README.md verbatim embeds axiom line #06 |
| `H0437` | `conflict` | README.md verbatim embeds axiom line #07 |
| `H0438` | `conflict` | README.md verbatim embeds axiom line #08 |
| `H0439` | `conflict` | README.md verbatim embeds axiom line #09 |
| `H0440` | `conflict` | README.md verbatim embeds axiom line #10 |
| `H0441` | `conflict` | README.md verbatim embeds axiom line #11 |
| `H0442` | `conflict` | README.md verbatim embeds axiom line #12 |
| `H0443` | `conflict` | README.md verbatim embeds axiom line #13 |
| `H0444` | `conflict` | README.md verbatim embeds axiom line #14 |
| `H0445` | `conflict` | README.md verbatim embeds axiom line #15 |
| `H0446` | `conflict` | README.md verbatim embeds axiom line #16 |
| `H0447` | `conflict` | README.md verbatim embeds axiom line #17 |
| `H0448` | `conflict` | README.md verbatim embeds axiom line #18 |
| `H0449` | `conflict` | README.md verbatim embeds axiom line #19 |
| `H0450` | `conflict` | README.md verbatim embeds axiom line #20 |
| `H0451` | `conflict` | README.md verbatim embeds axiom line #21 |
| `H0452` | `conflict` | README.md verbatim embeds axiom line #22 |
| `H0453` | `conflict` | README.md verbatim embeds axiom line #23 |
| `H0454` | `conflict` | README.md verbatim embeds axiom line #24 |
| `H0455` | `conflict` | README.md verbatim embeds axiom line #25 |
| `H0456` | `conflict` | README.md verbatim embeds axiom line #26 |
| `H0457` | `conflict` | README.md verbatim embeds axiom line #27 |
| `H0458` | `conflict` | README.md verbatim embeds axiom line #28 |
| `H0459` | `conflict` | README.md verbatim embeds axiom line #29 |
| `H0460` | `conflict` | README.md verbatim embeds axiom line #30 |
| `H0461` | `error` | Independent proof kernel 'lean_reference_wfail' reported PASS |
| `H0462` | `error` | Independent proof kernel 'leanchecker_fresh' reported PASS |
| `H0463` | `error` | Independent proof kernel 'leanchecker_paranoid_fresh' reported PASS |
| `H0464` | `error` | Independent proof kernel 'con_leche_verified' reported PASS |
| `H0465` | `error` | Independent proof kernel 'con_ron_verified' reported PASS |
| `H0466` | `error` | Independent proof kernel 'nanoda_bin' reported PASS |
| `H0467` | `concern` | con-leche verified exactly 71,822 declarations |
| `H0468` | `concern` | con-ron verified exactly 71,822 declarations |
| `H0469` | `concern` | nanoda_bin verified 73,259 declarations with no typechecker errors |
| `H0470` | `dilemma` | lean4lean upstream Windows v4.35.0 header incompatibility honestly documented |
| `H0471` | `hole` | Live negative tamper gate rejected false FinImplies Eq48 Eq374 (rejected_rc == 1) |
| `H0472` | `conflict` | Palomar 6/6 signature match gate passed |
| `H0473` | `conflict` | VerifyAxioms zero-banned-axiom gate passed (30 audited, 0 banned) |
| `H0474` | `error` | six_kernels_report.json overall all_passed == true |
| `H0475` | `conflict` | six_kernels_report.json toolchain == v4.35.0 |
| `H0476` | `conflict` | six_kernels_report.json records 12,733 total_lean_theorems |
| `H0477` | `concern` | Zero sorryAx substring in results/lean_axioms.txt |
| `H0478` | `concern` | Zero Lean.ofReduceBool substring in results/lean_axioms.txt |
| `H0479` | `concern` | Zero Lean.trustCompiler substring in results/lean_axioms.txt |
| `H0480` | `issue` | scripts/check_readme_axioms.py exists and checks verbatim block |
| `H0481` | `conflict` | formalization.yaml pins Lean v4.35.0 |
| `H0482` | `conflict` | formalization.yaml records 12,733 named theorems |
| `H0483` | `conflict` | formalization.yaml records 168,100 finite pairs |
| `H0484` | `conflict` | formalization.yaml records 69,069 finite true pairs |
| `H0485` | `conflict` | formalization.yaml records 99,031 finite false pairs |
| `H0486` | `conflict` | formalization.yaml records 104 finite classes |
| `H0487` | `conflict` | formalization.yaml records 105 general classes |
| `H0488` | `conflict` | formalization.yaml records 36 irreducible shelves |
| `H0489` | `conflict` | formalization.yaml documents nanoda_bin kernel |
| `H0490` | `conflict` | formalization.yaml documents con-leche kernel |
| `H0491` | `conflict` | formalization.yaml documents con-ron kernel |
| `H0492` | `conflict` | formalization.yaml documents leanchecker kernel |
| `H0493` | `conflict` | formalization.yaml includes author ORCID |
| `H0494` | `conflict` | formalization.yaml includes canonical author |
| `H0495` | `issue` | scripts/verify_lean_six_kernels.sh uses strict bash set -euo pipefail |
| `H0496` | `bug` | scripts/verify_lean_six_kernels.sh has LF line endings (no CRLF) |
| `H0497` | `bug` | scripts/audit-repo.sh has LF line endings (no CRLF) |
| `H0498` | `issue` | scripts/verify_six_kernels.py parses cleanly as valid Python AST |
| `H0499` | `concern` | docs/STATEMENT_FIDELITY.md maps every paper theorem to exact Lean declaration |
| `H0500` | `gap` | scripts/verify_six_kernels.py configures explicit nanoda nat_extension & string_extension flags |

## Domain 6: Polyglot Native & Reference Differential Verification

| ID | R7 Class | Check Description |
|---|---|---|
| `H0501` | `concern` | rust/Cargo.toml has zero external dependencies |
| `H0502` | `conflict` | rust/Cargo.toml version matches VERSION (1.0.0) |
| `H0503` | `issue` | rust/Cargo.lock exists for deterministic builds |
| `H0504` | `concern` | rust/src/lib.rs enforces #![forbid(unsafe_code)] |
| `H0505` | `concern` | rust/src/bin/kb_prover.rs enforces #![forbid(unsafe_code)] |
| `H0506` | `concern` | rust/src/bin/verify_atlas.rs enforces #![forbid(unsafe_code)] |
| `H0507` | `error` | Rust verify report confirms unsafe_code == forbidden & external_crates == 0 |
| `H0508` | `error` | Rust clippy passed with zero warnings (-D warnings) |
| `H0509` | `error` | Rust cargo test --release passed |
| `H0510` | `error` | Rust verify_atlas report all_passed == true |
| `H0511` | `bug` | Rust verify_atlas verified M_{48,9} |
| `H0512` | `bug` | Rust src/lib.rs includes unit tests (#[cfg(test)]) |
| `H0513` | `issue` | Rust src/lib.rs has SPDX-License-Identifier: Apache-2.0 header |
| `H0514` | `issue` | Rust kb_prover.rs has SPDX-License-Identifier: Apache-2.0 header |
| `H0515` | `issue` | Rust verify_atlas.rs has SPDX-License-Identifier: Apache-2.0 header |
| `H0516` | `bug` | Rust src/lib.rs implements build_bad_laver & is_shelf |
| `H0517` | `bug` | Rust src/lib.rs contains zero unsafe blocks |
| `H0518` | `concern` | Rust Cargo.toml specifies Apache-2.0 license |
| `H0519` | `bug` | Rust kb_prover.rs emits deterministic paramodulation steps |
| `H0520` | `issue` | Rust source files use LF line endings |
| `H0521` | `error` | ISO C11 verifier report status == PASS |
| `H0522` | `error` | ISO C11 100,000-iteration fuzzer report status == PASS |
| `H0523` | `error` | ISO C11 mutation testing killed 6/6 mutants (100%) |
| `H0524` | `conflict` | Polyglot report agrees C11 mutation 6/6 killed |
| `H0525` | `issue` | c/verify_sd.c has SPDX-License-Identifier: Apache-2.0 header |
| `H0526` | `issue` | c/fuzz_sd.c has SPDX-License-Identifier: Apache-2.0 header |
| `H0527` | `issue` | c/c_mutate.py has SPDX-License-Identifier: Apache-2.0 header |
| `H0528` | `gap` | c/fuzz_sd.c provides LLVMFuzzerTestOneInput libfuzzer target |
| `H0529` | `bug` | c/fuzz_sd.c uses unsigned uint64_t xorshift64 (zero signed overflow UB) |
| `H0530` | `bug` | c/verify_sd.c uses fixed-width stdint.h types |
| `H0531` | `bug` | c/verify_sd.c checks M_{48,9}, nonMedialQ4, R5, F11, and Bad Laver |
| `H0532` | `bug` | c/verify_sd.c avoids unsafe gets/strcpy/sprintf functions |
| `H0533` | `bug` | c/fuzz_sd.c avoids unsafe gets/strcpy/sprintf functions |
| `H0534` | `hole` | C11 mutation detail #1 verified KILLED |
| `H0535` | `hole` | C11 mutation detail #2 verified KILLED |
| `H0536` | `hole` | C11 mutation detail #3 verified KILLED |
| `H0537` | `hole` | C11 mutation detail #4 verified KILLED |
| `H0538` | `hole` | C11 mutation detail #5 verified KILLED |
| `H0539` | `hole` | C11 mutation detail #6 verified KILLED |
| `H0540` | `issue` | c/c_mutate.py parses cleanly as valid Python AST |
| `H0541` | `error` | C++20 verifier report status == PASS |
| `H0542` | `gap` | cpp/verify_sd.cpp enforces compile-time constexpr static_assert proofs |
| `H0543` | `issue` | cpp/verify_sd.cpp has SPDX-License-Identifier: Apache-2.0 header |
| `H0544` | `bug` | cpp/verify_sd.cpp uses standard C++20 <array> with zero raw new/delete |
| `H0545` | `error` | Zig 0.17.1 verifier (zig test + ReleaseFast) reported PASS |
| `H0546` | `gap` | zig/verify_sd.zig contains at least 4 unit test blocks |
| `H0547` | `issue` | zig/verify_sd.zig has SPDX-License-Identifier: Apache-2.0 header |
| `H0548` | `bug` | zig/verify_sd.zig verifies buildBadLaver, Q4, R5, F11, and M_{48,9} |
| `H0549` | `error` | x86-64 ASM kernel verification reported PASS |
| `H0550` | `problem` | asm/sd_kernel.S supports dual Win64 and SysV x86-64 ABIs |
| `H0551` | `issue` | asm/sd_kernel.S has SPDX-License-Identifier: Apache-2.0 header |
| `H0552` | `issue` | asm/test_asm.c has SPDX-License-Identifier: Apache-2.0 header |
| `H0553` | `bug` | asm/sd_kernel.S preserves non-volatile registers & includes ret |
| `H0554` | `bug` | asm/test_asm.c tests ASM kernel against C reference on multiple orders |
| `H0555` | `bug` | eshkol/sd_frontier.esk has balanced Scheme parentheses |
| `H0556` | `issue` | eshkol/sd_frontier.esk has SPDX-License-Identifier: Apache-2.0 header |
| `H0557` | `dilemma` | Eshkol missing local interpreter honestly disclosed in polyglot report & LIMITATIONS.md |
| `H0558` | `dilemma` | Eshkol runtime unavailability honestly documented in DEVIATIONS.md |
| `H0559` | `error` | results/polyglot_verify_report.json all_passed == true |
| `H0560` | `issue` | C/C++/Zig/ASM/Eshkol files use LF line endings |
| `H0561` | `error` | Python AST syntax valid: c/c_mutate.py |
| `H0562` | `error` | Python AST syntax valid: examples/quickstart_demo.py |
| `H0563` | `error` | Python AST syntax valid: python/close_ld_atlas.py |
| `H0564` | `error` | Python AST syntax valid: python/emit_lean_atlas.py |
| `H0565` | `error` | Python AST syntax valid: python/finalize_ld_atlas.py |
| `H0566` | `error` | Python AST syntax valid: python/solve_ld_atlas.py |
| `H0567` | `error` | Python AST syntax valid: reference/oracle.py |
| `H0568` | `error` | Python AST syntax valid: scripts/check_readme_axioms.py |
| `H0569` | `error` | Python AST syntax valid: scripts/generate_figures.py |
| `H0570` | `error` | Python AST syntax valid: scripts/mutation_check.py |
| `H0571` | `error` | Python AST syntax valid: scripts/verify_six_kernels.py |
| `H0572` | `error` | Python AST syntax valid: tests/test_all.py |
| `H0573` | `issue` | Python SPDX header & LF hygiene: c/c_mutate.py |
| `H0574` | `issue` | Python SPDX header & LF hygiene: examples/quickstart_demo.py |
| `H0575` | `issue` | Python SPDX header & LF hygiene: python/close_ld_atlas.py |
| `H0576` | `issue` | Python SPDX header & LF hygiene: python/emit_lean_atlas.py |
| `H0577` | `issue` | Python SPDX header & LF hygiene: python/finalize_ld_atlas.py |
| `H0578` | `issue` | Python SPDX header & LF hygiene: python/solve_ld_atlas.py |
| `H0579` | `issue` | Python SPDX header & LF hygiene: reference/oracle.py |
| `H0580` | `issue` | Python SPDX header & LF hygiene: scripts/check_readme_axioms.py |
| `H0581` | `issue` | Python SPDX header & LF hygiene: scripts/generate_figures.py |
| `H0582` | `issue` | Python SPDX header & LF hygiene: scripts/mutation_check.py |
| `H0583` | `issue` | Python SPDX header & LF hygiene: scripts/verify_six_kernels.py |
| `H0584` | `issue` | Python SPDX header & LF hygiene: tests/test_all.py |
| `H0585` | `error` | Python reference oracle PASS & strictly stdlib (zero pip dependencies) |
| `H0586` | `error` | Python mutation check killed 6/6 mutants (100%) & matches polyglot report |
| `H0587` | `hole` | Python mutation detail #1 verified KILLED |
| `H0588` | `hole` | Python mutation detail #2 verified KILLED |
| `H0589` | `hole` | Python mutation detail #3 verified KILLED |
| `H0590` | `hole` | Python mutation detail #4 verified KILLED |
| `H0591` | `hole` | Python mutation detail #5 verified KILLED |
| `H0592` | `hole` | Python mutation detail #6 verified KILLED |
| `H0593` | `gap` | tests/test_all.py defines test_track1_exact_atlas_cardinality |
| `H0594` | `gap` | tests/test_all.py defines test_track1_m_e48_n9_positive_and_negative |
| `H0595` | `gap` | tests/test_all.py defines test_track2_classical_and_bad_laver_laws |
| `H0596` | `gap` | tests/test_all.py defines test_track3_non_medial_q4_and_qybe |
| `H0597` | `gap` | tests/test_all.py defines test_track4_finite_vs_infinite_zeropotent_partition |
| `H0598` | `gap` | tests/test_all.py defines test_track5_r5_and_f11_witnesses |
| `H0599` | `gap` | tests/test_all.py defines test_cross_engine_reports_consistent |
| `H0600` | `gap` | tests/test_all.py defines test_prop_check_qybe_and_isomorphism_invariance |

## Domain 7: Classical Quantum-Information Stack (Moonlab, QGTL, QRNG)

| ID | R7 Class | Check Description |
|---|---|---|
| `H0601` | `issue` | third_party/moonlab/ directory exists and is non-empty |
| `H0602` | `issue` | third_party/moonlab/LICENSE MIT license file present |
| `H0603` | `issue` | THIRD_PARTY_NOTICES.md attributes third_party/moonlab |
| `H0604` | `issue` | REUSE.toml covers third_party/** (incl. moonlab) under MIT |
| `H0605` | `concern` | third_party/moonlab contains zero stale upstream project tokens |
| `H0606` | `issue` | third_party/qgtl/ directory exists and is non-empty |
| `H0607` | `issue` | third_party/qgtl/LICENSE MIT license file present |
| `H0608` | `issue` | THIRD_PARTY_NOTICES.md attributes third_party/qgtl |
| `H0609` | `issue` | REUSE.toml covers third_party/** (incl. qgtl) under MIT |
| `H0610` | `concern` | third_party/qgtl contains zero stale upstream project tokens |
| `H0611` | `issue` | third_party/quantum_rng/ directory exists and is non-empty |
| `H0612` | `issue` | third_party/quantum_rng/LICENSE MIT license file present |
| `H0613` | `issue` | THIRD_PARTY_NOTICES.md attributes third_party/quantum_rng |
| `H0614` | `issue` | REUSE.toml covers third_party/** (incl. quantum_rng) under MIT |
| `H0615` | `concern` | third_party/quantum_rng contains zero stale upstream project tokens |
| `H0616` | `issue` | Vendored asset integrity: third_party/README.md |
| `H0617` | `issue` | Vendored asset integrity: third_party/moonlab/LICENSE |
| `H0618` | `issue` | Vendored asset integrity: third_party/moonlab/PROVENANCE.md |
| `H0619` | `issue` | Vendored asset integrity: third_party/moonlab/moonlab.js |
| `H0620` | `issue` | Vendored asset integrity: third_party/moonlab/moonlab.wasm |
| `H0621` | `issue` | Vendored asset integrity: third_party/qgtl/LICENSE |
| `H0622` | `issue` | Vendored asset integrity: third_party/qgtl/PROVENANCE.md |
| `H0623` | `issue` | Vendored asset integrity: third_party/qgtl/include/quantum_geometric/distributed/differential_geometry.h |
| `H0624` | `issue` | Vendored asset integrity: third_party/qgtl/src/quantum_geometric/distributed/differential_geometry.c |
| `H0625` | `issue` | Vendored asset integrity: third_party/qgtl/stub/cblas.h |
| `H0626` | `issue` | Vendored asset integrity: third_party/quantum_rng/LICENSE |
| `H0627` | `issue` | Vendored asset integrity: third_party/quantum_rng/PROVENANCE.md |
| `H0628` | `issue` | Vendored asset integrity: third_party/quantum_rng/src/common/secure_memory.h |
| `H0629` | `issue` | Vendored asset integrity: third_party/quantum_rng/src/quantum_rng/quantum_rng.c |
| `H0630` | `issue` | Vendored asset integrity: third_party/quantum_rng/src/quantum_rng/quantum_rng.h |
| `H0631` | `error` | Moonlab report all_passed == true |
| `H0632` | `dilemma` | Moonlab report explicitly states classical CPU simulation (no quantum hardware) |
| `H0633` | `conflict` | Moonlab report uses nonMedialQ4 on 6 qubits (dim = 64) |
| `H0634` | `error` | Moonlab QYBE tested 500 states with exact 0.0 max L2 error |
| `H0635` | `concern` | Moonlab unitarity error < 1e-14 |
| `H0636` | `hole` | Moonlab negative tampered control breaks QYBE with L2 error > 0.1 |
| `H0637` | `bug` | Moonlab braided separable state entanglement purity equals exact 5/8 = 0.625 |
| `H0638` | `issue` | stack/sd_moonlab.cjs has SPDX-License-Identifier: Apache-2.0 header |
| `H0639` | `dilemma` | stack/sd_moonlab.cjs header explicitly disclaims quantum hardware |
| `H0640` | `bug` | stack/sd_moonlab.cjs uses LF line endings |
| `H0641` | `concern` | Moonlab mixer_first5 contains exactly 5 64-bit hex words |
| `H0642` | `conflict` | Moonlab JS BigInt mixer word #1 == e25aada802f76bc6 |
| `H0643` | `conflict` | Moonlab JS BigInt mixer word #2 == 7af75fe4343cbf15 |
| `H0644` | `conflict` | Moonlab JS BigInt mixer word #3 == fb2a7ef1f5b290b2 |
| `H0645` | `conflict` | Moonlab JS BigInt mixer word #4 == 15f2b4968ccc6e80 |
| `H0646` | `conflict` | Moonlab JS BigInt mixer word #5 == cf757c5761648a52 |
| `H0647` | `gap` | Moonlab report schema field 'engine' non-null |
| `H0648` | `gap` | Moonlab report schema field 'honest_label' non-null |
| `H0649` | `gap` | Moonlab report schema field 'quandle' non-null |
| `H0650` | `gap` | Moonlab report schema field 'qubits' non-null |
| `H0651` | `gap` | Moonlab report schema field 'dimension' non-null |
| `H0652` | `gap` | Moonlab report schema field 'states_tested' non-null |
| `H0653` | `gap` | Moonlab report schema field 'max_qybe_l2_err' non-null |
| `H0654` | `gap` | Moonlab report schema field 'max_unitarity_err' non-null |
| `H0655` | `gap` | Moonlab report schema field 'tampered_control_max_l2_err' non-null |
| `H0656` | `error` | QGTL report all_passed == true |
| `H0657` | `dilemma` | QGTL report explicitly states classical CPU simulation |
| `H0658` | `conflict` | QGTL tests 16 braided basis rays -> 120 orthogonal pairs |
| `H0659` | `error` | QGTL maximum orthogonality deviation == 0.0 |
| `H0660` | `concern` | QGTL Fubini-Study analytic g_tt == 0.25 |
| `H0661` | `concern` | QGTL Fubini-Study numerical max g_tt error < 1e-7 |
| `H0662` | `issue` | stack/sd_qgtl.c has SPDX-License-Identifier: Apache-2.0 header |
| `H0663` | `dilemma` | stack/sd_qgtl.c explicitly disclaims quantum hardware |
| `H0664` | `bug` | stack/sd_qgtl.c uses LF line endings |
| `H0665` | `conflict` | QGTL report matches paper/data/qgtl_geodesic.dat sample count |
| `H0666` | `concern` | QGTL Fubini-Study geodesic sample #01 accurate within 1e-7 |
| `H0667` | `concern` | QGTL Fubini-Study geodesic sample #02 accurate within 1e-7 |
| `H0668` | `concern` | QGTL Fubini-Study geodesic sample #03 accurate within 1e-7 |
| `H0669` | `concern` | QGTL Fubini-Study geodesic sample #04 accurate within 1e-7 |
| `H0670` | `concern` | QGTL Fubini-Study geodesic sample #05 accurate within 1e-7 |
| `H0671` | `concern` | QGTL Fubini-Study geodesic sample #06 accurate within 1e-7 |
| `H0672` | `concern` | QGTL Fubini-Study geodesic sample #07 accurate within 1e-7 |
| `H0673` | `concern` | QGTL Fubini-Study geodesic sample #08 accurate within 1e-7 |
| `H0674` | `concern` | QGTL Fubini-Study geodesic sample #09 accurate within 1e-7 |
| `H0675` | `concern` | QGTL Fubini-Study geodesic sample #10 accurate within 1e-7 |
| `H0676` | `concern` | QGTL Fubini-Study geodesic sample #11 accurate within 1e-7 |
| `H0677` | `concern` | QGTL Fubini-Study geodesic sample #12 accurate within 1e-7 |
| `H0678` | `concern` | QGTL Fubini-Study geodesic sample #13 accurate within 1e-7 |
| `H0679` | `concern` | QGTL Fubini-Study geodesic sample #14 accurate within 1e-7 |
| `H0680` | `concern` | QGTL Fubini-Study geodesic sample #15 accurate within 1e-7 |
| `H0681` | `error` | QRNG report confirms kat_passed == true & 100,000 checks |
| `H0682` | `conflict` | Bit-exact C11 QRNG vs Moonlab JS BigInt match == true |
| `H0683` | `issue` | stack/sd_qrng.c has SPDX-License-Identifier: Apache-2.0 header |
| `H0684` | `dilemma` | stack/sd_qrng.c explicitly notes deterministic classical PRNG/KAT mixer |
| `H0685` | `bug` | stack/sd_qrng.c uses LF line endings |
| `H0686` | `bug` | stack/sd_qrng.c exercises 100,000 M_{48,9} randomized checks |
| `H0687` | `conflict` | C11 QRNG output word #1 == e25aada802f76bc6 (bit-exact with Moonlab JS) |
| `H0688` | `conflict` | C11 QRNG output word #2 == 7af75fe4343cbf15 (bit-exact with Moonlab JS) |
| `H0689` | `conflict` | C11 QRNG output word #3 == fb2a7ef1f5b290b2 (bit-exact with Moonlab JS) |
| `H0690` | `conflict` | C11 QRNG output word #4 == 15f2b4968ccc6e80 (bit-exact with Moonlab JS) |
| `H0691` | `conflict` | C11 QRNG output word #5 == cf757c5761648a52 (bit-exact with Moonlab JS) |
| `H0692` | `dilemma` | README.md contains zero quantum-hardware / quantum-advantage claims |
| `H0693` | `dilemma` | CLAIMS.md contains zero quantum-hardware / quantum-advantage claims |
| `H0694` | `dilemma` | LIMITATIONS.md contains zero quantum-hardware / quantum-advantage claims |
| `H0695` | `dilemma` | paper/main.tex contains zero quantum-hardware / quantum-advantage claims |
| `H0696` | `dilemma` | docs/ARCHITECTURE.md contains zero quantum-hardware / quantum-advantage claims |
| `H0697` | `dilemma` | docs/faq.md contains zero quantum-hardware / quantum-advantage claims |
| `H0698` | `dilemma` | docs/AI.md contains zero quantum-hardware / quantum-advantage claims |
| `H0699` | `dilemma` | AGENTS.md contains zero quantum-hardware / quantum-advantage claims |
| `H0700` | `dilemma` | docs/site/index.html contains zero quantum-hardware / quantum-advantage claims |

## Domain 8: AMS-LaTeX Manuscript, Verified Citations & Frozen Dist

| ID | R7 Class | Check Description |
|---|---|---|
| `H0701` | `error` | paper/main.tex uses amsart documentclass |
| `H0702` | `conflict` | paper/main.tex author is Alexander Stephen Donahue |
| `H0703` | `conflict` | paper/main.tex includes exact ORCID 0009-0006-8168-9648 |
| `H0704` | `conflict` | paper/main.tex affiliation is Independent Researcher, Spokane, WA, USA |
| `H0705` | `conflict` | paper/main.tex contains ZERO '0thernes LLC' references |
| `H0706` | `dilemma` | paper/main.tex explicitly states Not Peer Reviewed |
| `H0707` | `dilemma` | paper/main.tex includes transparent AI-assistance & CRediT disclosure |
| `H0708` | `bug` | Every \ref{...} in paper/main.tex resolves to an existing \label{...} |
| `H0709` | `bug` | Every \cite{...} in paper/main.tex resolves to an entry in references.bib |
| `H0710` | `gap` | Every entry in paper/references.bib is cited in paper/main.tex (zero orphan refs) |
| `H0711` | `bug` | All \begin{env} / \end{env} pairs in paper/main.tex are strictly balanced |
| `H0712` | `bug` | TikZ Figure 4 uses backgrounds library + on background layer (no label occlusion) |
| `H0713` | `issue` | paper/main.tex uses LF line endings |
| `H0714` | `issue` | paper/references.bib uses LF line endings |
| `H0715` | `conflict` | paper/main.tex reports exact 12,733 Lean theorems |
| `H0716` | `conflict` | paper/main.tex reports exact 410 chiral equations |
| `H0717` | `conflict` | paper/main.tex reports exact 168,100 finite pairs |
| `H0718` | `conflict` | paper/main.tex reports exact 69,069 finite TRUE pairs |
| `H0719` | `conflict` | paper/main.tex reports exact 99,031 finite FALSE pairs |
| `H0720` | `conflict` | paper/main.tex reports exact 69,053 general TRUE pairs |
| `H0721` | `conflict` | paper/main.tex reports exact 104 finite equivalence classes |
| `H0722` | `conflict` | paper/main.tex reports exact 105 general equivalence classes |
| `H0723` | `conflict` | paper/main.tex reports exact 243 Hasse cover edges |
| `H0724` | `conflict` | paper/main.tex reports exact 855 atomic proof edges |
| `H0725` | `conflict` | paper/main.tex reports exact 36 irreducible finite shelves |
| `H0726` | `conflict` | paper/main.tex reports exact 10,816 quotient matrix theorems |
| `H0727` | `conflict` | paper/main.tex reports exact 71,822 con-leche/con-ron declarations |
| `H0728` | `conflict` | paper/main.tex reports exact 73,259 nanoda declarations |
| `H0729` | `conflict` | paper/main.tex reports exact QGTL geodesic error 6.86e-9 |
| `H0730` | `conflict` | paper/main.tex reports exact Moonlab entanglement purity 5/8 = 0.625 |
| `H0731` | `issue` | BibTeX entry 'laver1992' has author, title, and year fields |
| `H0732` | `blindspot` | BibTeX entry 'laver1992' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0733` | `issue` | BibTeX entry 'laver1995' has author, title, and year fields |
| `H0734` | `blindspot` | BibTeX entry 'laver1995' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0735` | `issue` | BibTeX entry 'dougherty1993' has author, title, and year fields |
| `H0736` | `blindspot` | BibTeX entry 'dougherty1993' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0737` | `issue` | BibTeX entry 'dehornoy1994' has author, title, and year fields |
| `H0738` | `blindspot` | BibTeX entry 'dehornoy1994' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0739` | `issue` | BibTeX entry 'dehornoy1996' has author, title, and year fields |
| `H0740` | `blindspot` | BibTeX entry 'dehornoy1996' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0741` | `issue` | BibTeX entry 'jezek1997' has author, title, and year fields |
| `H0742` | `blindspot` | BibTeX entry 'jezek1997' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0743` | `issue` | BibTeX entry 'dehornoy1998' has author, title, and year fields |
| `H0744` | `blindspot` | BibTeX entry 'dehornoy1998' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0745` | `issue` | BibTeX entry 'dehornoy2000' has author, title, and year fields |
| `H0746` | `blindspot` | BibTeX entry 'dehornoy2000' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0747` | `issue` | BibTeX entry 'joyce1982' has author, title, and year fields |
| `H0748` | `blindspot` | BibTeX entry 'joyce1982' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0749` | `issue` | BibTeX entry 'matveev1984' has author, title, and year fields |
| `H0750` | `blindspot` | BibTeX entry 'matveev1984' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0751` | `issue` | BibTeX entry 'brieskorn1988' has author, title, and year fields |
| `H0752` | `blindspot` | BibTeX entry 'brieskorn1988' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0753` | `issue` | BibTeX entry 'drinfeld1992' has author, title, and year fields |
| `H0754` | `blindspot` | BibTeX entry 'drinfeld1992' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0755` | `issue` | BibTeX entry 'etingof1999' has author, title, and year fields |
| `H0756` | `blindspot` | BibTeX entry 'etingof1999' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0757` | `issue` | BibTeX entry 'rump2007' has author, title, and year fields |
| `H0758` | `blindspot` | BibTeX entry 'rump2007' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0759` | `issue` | BibTeX entry 'guarnieri2017' has author, title, and year fields |
| `H0760` | `blindspot` | BibTeX entry 'guarnieri2017' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0761` | `issue` | BibTeX entry 'smith1992' has author, title, and year fields |
| `H0762` | `blindspot` | BibTeX entry 'smith1992' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0763` | `issue` | BibTeX entry 'etp2025' has author, title, and year fields |
| `H0764` | `blindspot` | BibTeX entry 'etp2025' verified in crossref_verified.json or LITERATURE_SEARCH_LOG.md |
| `H0765` | `gap` | Paper data file exists & non-empty: paper/data/laver_pow2.dat |
| `H0766` | `conflict` | Paper data file referenced by paper/main.tex: paper/data/laver_pow2.dat |
| `H0767` | `issue` | Paper data file uses LF line endings: paper/data/laver_pow2.dat |
| `H0768` | `gap` | Paper data file exists & non-empty: paper/data/laver_odd.dat |
| `H0769` | `conflict` | Paper data file referenced by paper/main.tex: paper/data/laver_odd.dat |
| `H0770` | `issue` | Paper data file uses LF line endings: paper/data/laver_odd.dat |
| `H0771` | `gap` | Paper data file exists & non-empty: paper/data/laver_even.dat |
| `H0772` | `conflict` | Paper data file referenced by paper/main.tex: paper/data/laver_even.dat |
| `H0773` | `issue` | Paper data file uses LF line endings: paper/data/laver_even.dat |
| `H0774` | `gap` | Paper data file exists & non-empty: paper/data/laver_band3.dat |
| `H0775` | `conflict` | Paper data file referenced by paper/main.tex: paper/data/laver_band3.dat |
| `H0776` | `issue` | Paper data file uses LF line endings: paper/data/laver_band3.dat |
| `H0777` | `gap` | Paper data file exists & non-empty: paper/data/model_orders.dat |
| `H0778` | `conflict` | Paper data file referenced by paper/main.tex: paper/data/model_orders.dat |
| `H0779` | `issue` | Paper data file uses LF line endings: paper/data/model_orders.dat |
| `H0780` | `gap` | Paper data file exists & non-empty: paper/data/qgtl_geodesic.dat |
| `H0781` | `conflict` | Paper data file referenced by paper/main.tex: paper/data/qgtl_geodesic.dat |
| `H0782` | `issue` | Paper data file uses LF line endings: paper/data/qgtl_geodesic.dat |
| `H0783` | `gap` | Paper data file exists & non-empty: paper/data/quotient_heatmap.tex |
| `H0784` | `conflict` | Paper data file referenced by paper/main.tex: paper/data/quotient_heatmap.tex |
| `H0785` | `issue` | Paper data file uses LF line endings: paper/data/quotient_heatmap.tex |
| `H0786` | `error` | Frozen PDF exists in dist/ |
| `H0787` | `error` | Frozen PDF starts with valid %PDF- magic header |
| `H0788` | `concern` | Frozen PDF size is between 100 KiB and 5 MiB |
| `H0789` | `conflict` | Frozen PDF ends with %%EOF marker |
| `H0790` | `error` | Clean-room arXiv tarball exists in dist/ |
| `H0791` | `error` | arXiv tarball contains main.tex |
| `H0792` | `error` | arXiv tarball contains references.bib |
| `H0793` | `gap` | arXiv tarball contains all 7 data/ plotting tables |
| `H0794` | `bug` | arXiv tarball contains ZERO .pdf, .aux, .log, or .bbl junk |
| `H0795` | `bug` | arXiv tarball contains ZERO hidden/macOS dot-files |
| `H0796` | `concern` | arXiv tarball uses deterministic uid/gid = 0 |
| `H0797` | `conflict` | arXiv tarball main.tex is byte-identical to paper/main.tex |
| `H0798` | `conflict` | arXiv tarball references.bib is byte-identical to paper/references.bib |
| `H0799` | `issue` | Zero leftover build clutter in paper/ directory |
| `H0800` | `gap` | docs/LITERATURE_SEARCH_LOG.md documents search methodology & live API verification |

## Domain 9: Interactive WCAG 2.2 AA Site, SVGs & Link Integrity

| ID | R7 Class | Check Description |
|---|---|---|
| `H0801` | `issue` | index.html declares <html lang="en"> |
| `H0802` | `issue` | index.html starts with HTML5 doctype |
| `H0803` | `issue` | index.html declares UTF-8 charset |
| `H0804` | `issue` | index.html declares responsive viewport meta |
| `H0805` | `concern` | index.html declares strict Content-Security-Policy |
| `H0806` | `concern` | CSP restricts default-src to 'self' |
| `H0807` | `concern` | CSP bans 'unsafe-inline' scripts/styles |
| `H0808` | `concern` | CSP bans 'unsafe-eval' |
| `H0809` | `concern` | index.html has zero inline onclick= event handlers |
| `H0810` | `issue` | index.html has zero inline style= attributes |
| `H0811` | `concern` | index.html has zero inline <script> code blocks |
| `H0812` | `concern` | index.html loads zero external CDN scripts |
| `H0813` | `concern` | index.html loads zero third-party font trackers |
| `H0814` | `issue` | index.html uses semantic <header> landmark |
| `H0815` | `issue` | index.html uses semantic <nav> landmark |
| `H0816` | `issue` | index.html uses semantic <main> landmark |
| `H0817` | `issue` | index.html uses semantic <footer> landmark |
| `H0818` | `issue` | index.html provides keyboard skip-to-content link |
| `H0819` | `issue` | index.html includes ARIA accessibility attributes |
| `H0820` | `issue` | index.html includes ARIA role landmarks |
| `H0821` | `issue` | index.html includes primary <h1> heading |
| `H0822` | `conflict` | index.html displays exact 12,733 Lean theorem count |
| `H0823` | `conflict` | index.html displays exact 168,100 finite pair count |
| `H0824` | `conflict` | index.html credits canonical author |
| `H0825` | `conflict` | index.html links canonical ORCID |
| `H0826` | `conflict` | index.html contains zero '0thernes LLC' references |
| `H0827` | `dilemma` | index.html discloses preprint status |
| `H0828` | `bug` | index.html loads atlas_data.js and app.js |
| `H0829` | `bug` | index.html loads external style.css |
| `H0830` | `issue` | style.css defines high-visibility :focus-visible rings |
| `H0831` | `issue` | style.css honors prefers-reduced-motion media query |
| `H0832` | `issue` | style.css defines structured CSS custom properties |
| `H0833` | `concern` | app.js avoids raw innerHTML XSS sink (uses DOM textContent/createElement) |
| `H0834` | `concern` | app.js contains zero eval() or new Function() |
| `H0835` | `issue` | app.js enables strict mode ('use strict') |
| `H0836` | `conflict` | atlas_data.js embeds 410 equations, 104 classes & 36 models |
| `H0837` | `issue` | docs/site/index.html uses LF line endings |
| `H0838` | `issue` | docs/site/style.css uses LF line endings |
| `H0839` | `issue` | docs/site/app.js uses LF line endings |
| `H0840` | `issue` | docs/site/atlas_data.js uses LF line endings |
| `H0841` | `error` | SVG well-formed XML: docs/media/fig1_chiral_atlas_structure.svg |
| `H0842` | `issue` | SVG explicit viewBox attribute: docs/media/fig1_chiral_atlas_structure.svg |
| `H0843` | `issue` | SVG accessibility <title> element: docs/media/fig1_chiral_atlas_structure.svg |
| `H0844` | `issue` | SVG accessibility <desc> & aria-label: docs/media/fig1_chiral_atlas_structure.svg |
| `H0845` | `concern` | SVG uses Okabe-Ito colorblind-safe palette: docs/media/fig1_chiral_atlas_structure.svg |
| `H0846` | `concern` | SVG contains zero <script> tags: docs/media/fig1_chiral_atlas_structure.svg |
| `H0847` | `conflict` | SVG contains zero '0thernes LLC' references: docs/media/fig1_chiral_atlas_structure.svg |
| `H0848` | `issue` | SVG uses LF line endings & non-trivial size: docs/media/fig1_chiral_atlas_structure.svg |
| `H0849` | `error` | SVG well-formed XML: docs/media/fig2_bad_laver_2adic_bands.svg |
| `H0850` | `issue` | SVG explicit viewBox attribute: docs/media/fig2_bad_laver_2adic_bands.svg |
| `H0851` | `issue` | SVG accessibility <title> element: docs/media/fig2_bad_laver_2adic_bands.svg |
| `H0852` | `issue` | SVG accessibility <desc> & aria-label: docs/media/fig2_bad_laver_2adic_bands.svg |
| `H0853` | `concern` | SVG uses Okabe-Ito colorblind-safe palette: docs/media/fig2_bad_laver_2adic_bands.svg |
| `H0854` | `concern` | SVG contains zero <script> tags: docs/media/fig2_bad_laver_2adic_bands.svg |
| `H0855` | `conflict` | SVG contains zero '0thernes LLC' references: docs/media/fig2_bad_laver_2adic_bands.svg |
| `H0856` | `issue` | SVG uses LF line endings & non-trivial size: docs/media/fig2_bad_laver_2adic_bands.svg |
| `H0857` | `error` | SVG well-formed XML: docs/media/fig3_five_track_architecture.svg |
| `H0858` | `issue` | SVG explicit viewBox attribute: docs/media/fig3_five_track_architecture.svg |
| `H0859` | `issue` | SVG accessibility <title> element: docs/media/fig3_five_track_architecture.svg |
| `H0860` | `issue` | SVG accessibility <desc> & aria-label: docs/media/fig3_five_track_architecture.svg |
| `H0861` | `concern` | SVG uses Okabe-Ito colorblind-safe palette: docs/media/fig3_five_track_architecture.svg |
| `H0862` | `concern` | SVG contains zero <script> tags: docs/media/fig3_five_track_architecture.svg |
| `H0863` | `conflict` | SVG contains zero '0thernes LLC' references: docs/media/fig3_five_track_architecture.svg |
| `H0864` | `issue` | SVG uses LF line endings & non-trivial size: docs/media/fig3_five_track_architecture.svg |
| `H0865` | `error` | SVG well-formed XML: docs/media/fig4_qybe_qgtl_geodesic.svg |
| `H0866` | `issue` | SVG explicit viewBox attribute: docs/media/fig4_qybe_qgtl_geodesic.svg |
| `H0867` | `issue` | SVG accessibility <title> element: docs/media/fig4_qybe_qgtl_geodesic.svg |
| `H0868` | `issue` | SVG accessibility <desc> & aria-label: docs/media/fig4_qybe_qgtl_geodesic.svg |
| `H0869` | `concern` | SVG uses Okabe-Ito colorblind-safe palette: docs/media/fig4_qybe_qgtl_geodesic.svg |
| `H0870` | `concern` | SVG contains zero <script> tags: docs/media/fig4_qybe_qgtl_geodesic.svg |
| `H0871` | `conflict` | SVG contains zero '0thernes LLC' references: docs/media/fig4_qybe_qgtl_geodesic.svg |
| `H0872` | `issue` | SVG uses LF line endings & non-trivial size: docs/media/fig4_qybe_qgtl_geodesic.svg |
| `H0873` | `error` | SVG well-formed XML: docs/media/social-preview.svg |
| `H0874` | `issue` | SVG explicit viewBox attribute: docs/media/social-preview.svg |
| `H0875` | `issue` | SVG accessibility <title> element: docs/media/social-preview.svg |
| `H0876` | `issue` | SVG accessibility <desc> & aria-label: docs/media/social-preview.svg |
| `H0877` | `concern` | SVG uses Okabe-Ito colorblind-safe palette: docs/media/social-preview.svg |
| `H0878` | `concern` | SVG contains zero <script> tags: docs/media/social-preview.svg |
| `H0879` | `conflict` | SVG contains zero '0thernes LLC' references: docs/media/social-preview.svg |
| `H0880` | `issue` | SVG uses LF line endings & non-trivial size: docs/media/social-preview.svg |
| `H0881` | `bug` | All local Markdown links resolve cleanly in README.md |
| `H0882` | `bug` | All local Markdown links resolve cleanly in CLAIMS.md |
| `H0883` | `bug` | All local Markdown links resolve cleanly in LIMITATIONS.md |
| `H0884` | `bug` | All local Markdown links resolve cleanly in DEVIATIONS.md |
| `H0885` | `bug` | All local Markdown links resolve cleanly in ERRATA.md |
| `H0886` | `bug` | All local Markdown links resolve cleanly in REPLICATION.md |
| `H0887` | `bug` | All local Markdown links resolve cleanly in ROADMAP.md |
| `H0888` | `bug` | All local Markdown links resolve cleanly in UPGRADING.md |
| `H0889` | `bug` | All local Markdown links resolve cleanly in SECURITY.md |
| `H0890` | `bug` | All local Markdown links resolve cleanly in SUPPORT.md |
| `H0891` | `bug` | All local Markdown links resolve cleanly in CONTRIBUTING.md |
| `H0892` | `bug` | All local Markdown links resolve cleanly in CODE_OF_CONDUCT.md |
| `H0893` | `bug` | All local Markdown links resolve cleanly in AGENTS.md |
| `H0894` | `bug` | All local Markdown links resolve cleanly in CLAUDE.md |
| `H0895` | `bug` | All local Markdown links resolve cleanly in GEMINI.md |
| `H0896` | `bug` | All local Markdown links resolve cleanly in docs/ARCHITECTURE.md |
| `H0897` | `bug` | All local Markdown links resolve cleanly in docs/AI.md |
| `H0898` | `bug` | All local Markdown links resolve cleanly in docs/STATEMENT_FIDELITY.md |
| `H0899` | `bug` | All local Markdown links resolve cleanly in docs/operations.md |
| `H0900` | `bug` | All local Markdown links resolve cleanly in docs/faq.md |

## Domain 10: Build Standard v1.2.0, Legal Hygiene & Cryptographic Integrity

| ID | R7 Class | Check Description |
|---|---|---|
| `H0901` | `gap` | Governance artifact present, UTF-8 & non-empty: README.md |
| `H0902` | `gap` | Governance artifact present, UTF-8 & non-empty: LICENSE |
| `H0903` | `gap` | Governance artifact present, UTF-8 & non-empty: LICENSE-DOCS |
| `H0904` | `gap` | Governance artifact present, UTF-8 & non-empty: LICENSES/Apache-2.0.txt |
| `H0905` | `gap` | Governance artifact present, UTF-8 & non-empty: LICENSES/CC-BY-4.0.txt |
| `H0906` | `gap` | Governance artifact present, UTF-8 & non-empty: LICENSES/MIT.txt |
| `H0907` | `gap` | Governance artifact present, UTF-8 & non-empty: REUSE.toml |
| `H0908` | `gap` | Governance artifact present, UTF-8 & non-empty: THIRD_PARTY_NOTICES.md |
| `H0909` | `gap` | Governance artifact present, UTF-8 & non-empty: VERSION |
| `H0910` | `gap` | Governance artifact present, UTF-8 & non-empty: CHANGELOG.md |
| `H0911` | `gap` | Governance artifact present, UTF-8 & non-empty: CITATION.cff |
| `H0912` | `gap` | Governance artifact present, UTF-8 & non-empty: .zenodo.json |
| `H0913` | `gap` | Governance artifact present, UTF-8 & non-empty: CLAIMS.md |
| `H0914` | `gap` | Governance artifact present, UTF-8 & non-empty: LIMITATIONS.md |
| `H0915` | `gap` | Governance artifact present, UTF-8 & non-empty: DEVIATIONS.md |
| `H0916` | `gap` | Governance artifact present, UTF-8 & non-empty: ERRATA.md |
| `H0917` | `gap` | Governance artifact present, UTF-8 & non-empty: REPLICATION.md |
| `H0918` | `gap` | Governance artifact present, UTF-8 & non-empty: ROADMAP.md |
| `H0919` | `gap` | Governance artifact present, UTF-8 & non-empty: UPGRADING.md |
| `H0920` | `gap` | Governance artifact present, UTF-8 & non-empty: SECURITY.md |
| `H0921` | `gap` | Governance artifact present, UTF-8 & non-empty: SUPPORT.md |
| `H0922` | `gap` | Governance artifact present, UTF-8 & non-empty: CONTRIBUTING.md |
| `H0923` | `gap` | Governance artifact present, UTF-8 & non-empty: CODE_OF_CONDUCT.md |
| `H0924` | `gap` | Governance artifact present, UTF-8 & non-empty: AGENTS.md |
| `H0925` | `gap` | Governance artifact present, UTF-8 & non-empty: CLAUDE.md |
| `H0926` | `gap` | Governance artifact present, UTF-8 & non-empty: GEMINI.md |
| `H0927` | `gap` | Governance artifact present, UTF-8 & non-empty: .cursor/rules/build-standard.mdc |
| `H0928` | `gap` | Governance artifact present, UTF-8 & non-empty: llms.txt |
| `H0929` | `gap` | Governance artifact present, UTF-8 & non-empty: llms-full.txt |
| `H0930` | `gap` | Governance artifact present, UTF-8 & non-empty: justfile |
| `H0931` | `gap` | Governance artifact present, UTF-8 & non-empty: .gitignore |
| `H0932` | `gap` | Governance artifact present, UTF-8 & non-empty: .gitattributes |
| `H0933` | `gap` | Governance artifact present, UTF-8 & non-empty: .editorconfig |
| `H0934` | `gap` | Governance artifact present, UTF-8 & non-empty: .env.example |
| `H0935` | `gap` | Governance artifact present, UTF-8 & non-empty: repo.yaml |
| `H0936` | `gap` | Governance artifact present, UTF-8 & non-empty: repo-standard.schema.json |
| `H0937` | `gap` | Governance artifact present, UTF-8 & non-empty: formalization.yaml |
| `H0938` | `gap` | Governance artifact present, UTF-8 & non-empty: data/MANIFEST.sha256 |
| `H0939` | `gap` | Governance artifact present, UTF-8 & non-empty: .github/labels.yml |
| `H0940` | `gap` | Governance artifact present, UTF-8 & non-empty: .github/workflows/ci.yml |
| `H0941` | `conflict` | VERSION file equals exactly 1.0.0 |
| `H0942` | `conflict` | CHANGELOG.md includes ## [1.0.0] release section |
| `H0943` | `conflict` | CITATION.cff version matches 1.0.0 |
| `H0944` | `conflict` | .zenodo.json version matches 1.0.0 |
| `H0945` | `conflict` | lean/lakefile.toml version matches 1.0.0 |
| `H0946` | `conflict` | ORCID 0009-0006-8168-9648 matches in CITATION.cff, .zenodo.json & README.md |
| `H0947` | `conflict` | Author Alexander Stephen Donahue exact across CITATION.cff, .zenodo.json, LICENSE |
| `H0948` | `conflict` | Contact email 0_0@0thernes.art present in SECURITY.md, SUPPORT.md & CITATION.cff |
| `H0949` | `issue` | AGENTS.md size strictly under 32 KiB Codex default cap |
| `H0950` | `issue` | CLAUDE.md explicitly imports @AGENTS.md |
| `H0951` | `issue` | GEMINI.md explicitly points to AGENTS.md |
| `H0952` | `gap` | .github/labels.yml defines all 10 Build Standard R7 finding classes |
| `H0953` | `conflict` | R4 banned file absent: .github/dependabot.yml |
| `H0954` | `conflict` | R4 banned file absent: .github/dependabot.yaml |
| `H0955` | `conflict` | R4 banned file absent: renovate.json |
| `H0956` | `conflict` | R4 banned file absent: .github/pull_request_template.md |
| `H0957` | `conflict` | R4 banned file absent: .github/PULL_REQUEST_TEMPLATE.md |
| `H0958` | `conflict` | R4 banned file absent: .github/copilot-instructions.md |
| `H0959` | `conflict` | R4 banned file absent: .coderabbit.yaml |
| `H0960` | `conflict` | R4 banned file absent: .github/FUNDING.yml |
| `H0961` | `gap` | .github/ISSUE_TEMPLATE forms present (bug_report, mathematical_error, config) |
| `H0962` | `error` | Zero secret/credential patterns across all tracked source files |
| `H0963` | `gap` | Zero unfilled template placeholder markers across repository |
| `H0964` | `concern` | Zero tracked candidate files exceed 5 MB hygiene threshold |
| `H0965` | `conflict` | repo.yaml uses unquoted status values parsed cleanly by Audit-Repo.ps1 |
| `H0966` | `conflict` | Playbook v1.3 legal hygiene: zero '0thernes LLC' assertions repo-wide |
| `H0967` | `bug` | Zero stale unrelated project tokens across entire repository |
| `H0968` | `dilemma` | Preprint Not Peer Reviewed status explicitly stated in README.md |
| `H0969` | `dilemma` | Preprint Not Peer Reviewed status explicitly stated in CLAIMS.md |
| `H0970` | `dilemma` | Preprint Not Peer Reviewed status explicitly stated in .zenodo.json |
| `H0971` | `gap` | CLAIMS.md contains explicit falsification column for every claim |
| `H0972` | `gap` | Documentation artifact complete & non-empty: docs/ARCHITECTURE.md |
| `H0973` | `gap` | Documentation artifact complete & non-empty: docs/AI.md |
| `H0974` | `gap` | Documentation artifact complete & non-empty: docs/STATEMENT_FIDELITY.md |
| `H0975` | `gap` | Documentation artifact complete & non-empty: docs/threat-model.md |
| `H0976` | `gap` | Documentation artifact complete & non-empty: docs/operations.md |
| `H0977` | `gap` | Documentation artifact complete & non-empty: docs/faq.md |
| `H0978` | `gap` | Documentation artifact complete & non-empty: docs/glossary.md |
| `H0979` | `gap` | Documentation artifact complete & non-empty: docs/run-log.md |
| `H0980` | `gap` | Documentation artifact complete & non-empty: docs/adr/0001-chiral-ld-zero-mathlib-architecture.md |
| `H0981` | `gap` | Documentation artifact complete & non-empty: docs/adr/0002-binary-tree-dispatch-and-six-kernels.md |
| `H0982` | `gap` | Documentation artifact complete & non-empty: docs/reviews/TEN_PASS_REVIEW.md |
| `H0983` | `concern` | LIMITATIONS.md documents Lean4Lean, Eshkol, E677, E371 & classical-CPU bounds |
| `H0984` | `concern` | REPLICATION.md includes step-by-step clean-clone protocol & dated log |
| `H0985` | `concern` | llms.txt and llms-full.txt accurately reflect 12,733 theorems & 410x410 atlas |
| `H0986` | `error` | data/MANIFEST.sha256 live SHA-256 verification passes 100% |
| `H0987` | `issue` | CI workflow triggers on push (informational, zero PR gate required) |
| `H0988` | `issue` | CI workflow builds Lean 4 with lake build --wfail |
| `H0989` | `issue` | CI workflow runs polyglot verification & ASan/UBSan sanitizers |
| `H0990` | `issue` | CI workflow runs cross-platform ubuntu-latest + windows-latest matrix |
| `H0991` | `issue` | CI workflow includes report-only gitleaks secret scan |
| `H0992` | `issue` | CI workflow includes release checksums & attest-build-provenance |
| `H0993` | `issue` | CI workflow deploys WCAG 2.2 AA site to GitHub Pages |
| `H0994` | `gap` | justfile exposes one-word 'test' task recipe |
| `H0995` | `gap` | justfile exposes one-word 'verify' task recipe |
| `H0996` | `gap` | justfile exposes one-word 'paper' task recipe |
| `H0997` | `gap` | justfile exposes one-word 'audit' task recipe |
| `H0998` | `gap` | justfile exposes one-word 'reproduce' task recipe |
| `H0999` | `gap` | justfile exposes one-word 'sanitize' task recipe |
| `H1000` | `issue` | scripts/Audit-Repo.ps1, audit-repo.sh & audit-checks.tsv all present |
