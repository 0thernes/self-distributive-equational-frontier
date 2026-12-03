<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Frequently Asked Questions (`docs/faq.md`)

**Q1: Are the `12,733` Lean theorems genuine mathematical theorems, or generated tautology loops?**
Every single theorem is a distinct, non-redundant mathematical proposition: `10,816` individually named `104 × 104` quotient-poset theorems (`1,173` Hasse-chain proofs + `9,643` concrete finite-shelf refutations), `855` atomic edge proofs (`816` Knuth–Bendix traces + `25` BFS chains + `12` zero-axiom deep hand proofs + `2` Ježek finite-collapse edges), `410` class-collapse equivalences, `429` finite-shelf model theorems, and `~220` structural theorems across Bad Laver, QYBE, Skew Left Braces, Ježek–Dehornoy, and `E677`.

**Q2: Did you solve the unrestricted open problem `Finite.Equation677_implies_Equation255`?**
No. That parent conjecture remains **OPEN**. Track 5 proves the complete left self-distributive specialization (`LD + E677 ⇒ Idem ∧ E255`, zero axioms) and reduces the unrestricted finite conjecture to right-fixed-point existence (with CaDiCaL confirming no countermodel of order $n \le 6$).

**Q3: Did you use real quantum hardware for Moonlab, QGTL, or QRNG?**
No. All three run strictly on a classical CPU and sit **outside** the Lean 4.35.0 formal trust base.

**Q4: Why are there `104` finite equivalence classes but `105` general equivalence classes in Track 1?**
Because in finite shelves, Ježek's Theorem (generalized in `FiniteZeropotent.lean`) merges `E316` (`x ▷ x = y ▷ (y ▷ z)`) with `E313`/`E320` (`3`-triviality), whereas Dehornoy (1998) proved infinite free zeropotent LD-groupoids are not `3`-trivial.
