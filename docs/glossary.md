<!-- SPDX-License-Identifier: CC-BY-4.0 -->
<!-- Copyright (c) 2026 Alexander Stephen Donahue -->
# Glossary (`docs/glossary.md`)

- **Left Shelf (`IsShelf`):** A magma $(M, \triangleright)$ satisfying Left Self-Distributivity (`LD`): $x \triangleright (y \triangleright z) = (x \triangleright y) \triangleright (x \triangleright z)$.
- **Rack (`IsRack`):** A left shelf whose left translations $L_x(y) = x \triangleright y$ are all bijective.
- **Quandle (`IsQuandle`):** An idempotent rack ($x \triangleright x = x$).
- **Involutory Kei (`IsInvolutoryKei`):** A quandle satisfying $x \triangleright (x \triangleright y) = y$.
- **Medial / Entropic (`IsMedial`):** Satisfying $(x \triangleright y) \triangleright (z \triangleright w) = (x \triangleright z) \triangleright (y \triangleright w)$.
- **Chiral Order-$\le 3$ Identity:** A magma equation with $\le 3$ total occurrences of $\triangleright$, canonicalized up to variable renaming and equation symmetry ($s = t \leftrightarrow t = s$) without op-reversal symmetry.
- **Bad Laver Table ($S_n$):** Generalized Laver table on $\{0, \dots, n-1\}$ defined by $(n-1) \triangleright y = y \bmod n$, $x \triangleright 0 = x+1$, $x \triangleright (y+1) = (x \triangleright y) \triangleright (x+1)$; coincides with the classical Laver table $A_k$ when $n = 2^k$.
- **Zeropotent Shelf:** A shelf satisfying $x \triangleright x = 0$, $x \triangleright 0 = 0$, $0 \triangleright x = 0$ (equivalently $E_{367}: x \triangleright x = (y \triangleright y) \triangleright y$ modulo `LD`).
- **3-Triviality (`E320`):** The identity $x \triangleright x = a \triangleright (b \triangleright c)$.
- **Skew Left Brace:** An algebra $(A, +, \circ)$ with two group structures linked by $a \circ (b + c) = (a \circ b) - a + (a \circ c)$ (Guarnieri–Vendramin 2017).
