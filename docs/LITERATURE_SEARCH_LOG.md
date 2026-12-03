<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Literature Search & Live DOI Verification Log

Every citation in `paper/references.bib` was verified live against the Crossref REST API (`https://api.crossref.org/works`) and arXiv API (`https://export.arxiv.org/api/query`) on 2026-12-03, with raw responses preserved in `results/crossref_verified.json`.

## Verified Citations & Prior-Art Boundaries

| BibTeX Key | Verified Identifier | Year | Title & Venue | Role & Prior-Art Boundary |
|---|---|---|---|---|
| `laver1992` | `10.1016/0001-8708(92)90016-e` | 1992 | R. Laver, *The left distributive law and the freeness of an algebra of elementary embeddings*, Adv. Math. 91 | Classical Laver tables $A_k$ and rank-into-rank origin of LD |
| `laver1995` | `10.1006/aima.1995.1014` | 1995 | R. Laver, *On the algebra of elementary embeddings of a rank into itself*, Adv. Math. 110 | Period growth of $A_k$ and divisibility structure |
| `dougherty1993` | `10.1016/0168-0072(93)90012-3` | 1993 | R. Dougherty, *Critical points in an algebra of elementary embeddings*, Ann. Pure Appl. Logic 65 | Ackermannian lower bounds for Laver table periods |
| `dehornoy1994` | `10.2307/2154598` | 1994 | P. Dehornoy, *Braid groups and left distributive operations*, Trans. AMS 345 | Left-orderability of braid groups via free LD-systems |
| `dehornoy1996` | `10.2307/421170` | 1996 | P. Dehornoy, *Another use of set theory*, Bull. Symbolic Logic 2 | Survey of large cardinals and finite Laver tables |
| `jezek1997` | `10.1023/a:1022826819995` | 1997 | J. Ježek, *Enumerating left distributive groupoids*, Czech. Math. J. 47, 717–727 | Finite zeropotent LD-groupoids are 3-trivial (our Track 4 gives a constructive zero-`Classical.choice` generalization to `E316`) |
| `dehornoy1998` | `10.1080/00927879808826252` | 1998 | P. Dehornoy, *Free zeropotent left distributive systems*, Comm. Algebra 26, 1967–1978 | Infinite free zeropotent LD-groupoids are NOT 3-trivial (cited literature boundary separating finite vs. infinite for `E316/E367 -> E313`) |
| `dehornoy2000` | `10.1007/978-3-0348-8442-6` | 2000 | P. Dehornoy, *Braids and Self-Distributivity*, Birkhäuser Prog. Math. 192 | Canonical monograph on LD systems, Laver tables, and braids |
| `joyce1982` | `10.1016/0022-4049(82)90077-9` | 1982 | D. Joyce, *A classifying invariant of knots, the knot quandle*, JPAA 23 | Fundamental knot quandle axioms (idempotence + bijectivity + LD) |
| `matveev1984` | `10.1070/sm1984v047n01abeh002630` | 1984 | S. V. Matveev, *Distributive groupoids in knot theory*, Math. USSR Sb. 47 | Independent introduction of distributive groupoids / quandles |
| `brieskorn1988` | `10.1090/conm/078/975077` | 1988 | E. Brieskorn, *Automorphic sets and braids and singularities*, Contemp. Math. 78 | Automorphic sets (racks/quandles) and braid group representations |
| `drinfeld1992` | `10.1007/bfb0101175` | 1992 | V. G. Drinfeld, *On some unsolved problems in quantum group theory*, LNM 1510 | Formulation of set-theoretic Quantum Yang–Baxter solutions |
| `etingof1999` | `10.1215/s0012-7094-99-10007-x` | 1999 | P. Etingof, T. Schedler, A. Soloviev, *Set-theoretical solutions to the QYBE*, Duke Math. J. 100 | Structure groups and non-degenerate involutive QYBE solutions |
| `rump2007` | `10.1016/j.jalgebra.2006.03.040` | 2007 | W. Rump, *Braces, radical rings, and the QYBE*, J. Algebra 307 | Classical braces for involutive non-degenerate QYBE |
| `guarnieri2017` | `10.1090/mcom/3161` | 2017 | L. Guarnieri, L. Vendramin, *Skew braces and the Yang–Baxter equation*, Math. Comp. 86 | Skew left braces for non-involutive QYBE (formalized zero-axiom in our `Core.lean`) |
| `smith1992` | `10.1016/0012-365x(92)90297-s` | 1992 | J. D. H. Smith, *Quasigroups and quandles*, Discrete Math. 109 | Mediality and Latin quandles |
| `etp2025` | `arXiv:2512.07087` | 2025 | T. Tao et al., *The Equational Theories Project*, arXiv:2512.07087 | Order-$\le 4$ general magma implication graph; source of open finite problem `Equation677 -> Equation255` |

## Novelty & Overlap Check Against Prior Art
- **Zero overlap with `0thernes-research-archive`:** Checked all 31 registered papers in `registry/PAPERS.json`; none address chiral self-distributive implication graphs, Bad Laver 2-adic exact-LD lower bounds, skew left braces, Ježek–Dehornoy finite-vs-infinite separation, or `LD + E677 -> E255`.
- **Distinct from ETP (`arXiv:2512.07087`):** ETP studies general magmas modulo op-reversal symmetry (no background `LD` axiom); our Track 1 fixes the chiral background law `LD`, eliminates op-reversal symmetry (`410` chiral order-$\le 3$ laws), resolves 100% of all `168,100` finite-shelf pairs in Lean 4 with 36 irreducible shelves up to order `9` (`M_{48,9}`), and isolates the exact finite-vs-infinite zeropotent split (`104` vs `105` classes).
- **Correction caught during live verification:** `dehornoy1998` pages verified as `1967–1978` (corrected from initial draft note `2609–2636`).
