<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Errata (`ERRATA.md`)

No post-release errata have been reported for `v1.0.0`.

Pre-release corrections caught and resolved during formalization and hardening are
preserved transparently in `HARDENING_LOG.md` and `docs/LITERATURE_SEARCH_LOG.md`,
including:
- Refining `BadLaver.badLaver_mod_hom` from arbitrary divisor $q$ to the sharp necessary hypothesis `IsRowComplete q` (caught by Lean at $q = 3$).
- Correcting Dehornoy (1998) page range from draft note `2609–2636` to live-Crossref-verified `1967–1978` (`doi:10.1080/00927879808826252`).
- Fixing TikZ background layer ordering in Figure 4 of `paper/main.tex` caught during mandatory page-by-page visual PDF inspection.
