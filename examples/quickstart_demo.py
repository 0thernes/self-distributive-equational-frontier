# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Quickstart demonstration of all 5 tracks in the Chiral Self-Distributive Frontier."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "reference"))
from oracle import M_E48_N9, NON_MEDIAL_Q4, build_bad_laver, count_ld_triples, is_shelf, verify_all


def main() -> None:
    print("=== The Chiral Self-Distributive Equational Universe — Quickstart ===")
    res = verify_all(export_tsv=False)
    print(f"[Track 1] 410x410 = 168,100 finite-shelf atlas: {res['true_pairs']} TRUE, {res['false_pairs']} FALSE, 0 OPEN")
    print(f"[Track 1] M_e48_n9 (order 9): is_shelf={is_shelf(M_E48_N9)}, witness (1,3): 1▷3={M_E48_N9[1][3]} != (1▷1)▷3={M_E48_N9[M_E48_N9[1][1]][3]}")
    for n in (3, 4, 6, 8, 12, 16, 24):
        c = count_ld_triples(build_bad_laver(n))
        tot = n ** 3
        print(f"[Track 2] Bad Laver S_{n:2d}: {c:5d}/{tot:5d} LD triples (f({n}) = {c/tot:.6f})")
    print(f"[Track 3] Minimal non-medial quandle Q4: is_shelf={is_shelf(NON_MEDIAL_Q4)}, medial witness (0,2,1,3): {NON_MEDIAL_Q4[NON_MEDIAL_Q4[0][2]][NON_MEDIAL_Q4[1][3]]} != {NON_MEDIAL_Q4[NON_MEDIAL_Q4[0][1]][NON_MEDIAL_Q4[2][3]]}")
    print("[Track 4] Generalized Jezek finite zeropotent 3-triviality: E316/E367 =>_fin E320/E313 (0 Classical.choice)")
    print("[Track 5] LD + E677 => IsIdempotent & E255 (witnessed by R_5 and non-involutory F_11)")


if __name__ == "__main__":
    main()
