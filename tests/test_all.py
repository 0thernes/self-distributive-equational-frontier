# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Alexander Stephen Donahue
"""Comprehensive verification & adversarial regression test suite (unittest / pytest compatible)."""

from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "reference"))
from oracle import (
    M_E48_N9,
    NON_MEDIAL_Q4,
    build_bad_laver,
    count_ld_triples,
    is_shelf,
    satisfies_eq,
    verify_all,
)


class TestSelfDistributiveFrontier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        with open(ROOT / "data" / "ld_atlas_complete.json", encoding="utf-8") as f:
            cls.atlas = json.load(f)

    def test_track1_exact_atlas_cardinality(self) -> None:
        res = verify_all(export_tsv=False)
        self.assertTrue(res["all_passed"])
        self.assertEqual(res["equations"], 410)
        self.assertEqual(res["finite_classes"], 104)
        self.assertEqual(res["irreducible_models"], 36)
        self.assertEqual(res["true_pairs"], 69069)
        self.assertEqual(res["false_pairs"], 99031)
        self.assertEqual(res["open_pairs"], 0)

    def test_track1_m_e48_n9_positive_and_negative(self) -> None:
        eqs = self.atlas["equations"]
        self.assertTrue(is_shelf(M_E48_N9))
        self.assertTrue(satisfies_eq(M_E48_N9, eqs[48]))
        self.assertFalse(satisfies_eq(M_E48_N9, eqs[374]))
        # Negative tamper check: mutating (1,3) from 7 to 6 breaks LD!
        tampered = [row[:] for row in M_E48_N9]
        tampered[1][3] = 6
        self.assertFalse(is_shelf(tampered))

    def test_track2_classical_and_bad_laver_laws(self) -> None:
        for p in (1, 2, 4, 8, 16, 32):
            self.assertTrue(is_shelf(build_bad_laver(p)))
        for odd in range(3, 33, 2):
            t = build_bad_laver(odd)
            self.assertFalse(is_shelf(t))
            self.assertNotEqual(t[odd - 3][t[odd - 1][0]], t[t[odd - 3][odd - 1]][t[odd - 3][0]])
        for n in (6, 12, 24, 48):
            c = count_ld_triples(build_bad_laver(n))
            self.assertGreaterEqual(c * 3, 2 * (n ** 3))

    def test_track3_non_medial_q4_and_qybe(self) -> None:
        self.assertTrue(is_shelf(NON_MEDIAL_Q4))
        for x in range(4):
            self.assertEqual(NON_MEDIAL_Q4[x][x], x)
            self.assertEqual(sorted(NON_MEDIAL_Q4[x]), [0, 1, 2, 3])
        self.assertNotEqual(
            NON_MEDIAL_Q4[NON_MEDIAL_Q4[0][2]][NON_MEDIAL_Q4[1][3]],
            NON_MEDIAL_Q4[NON_MEDIAL_Q4[0][1]][NON_MEDIAL_Q4[2][3]],
        )

    def test_track4_finite_vs_infinite_zeropotent_partition(self) -> None:
        meta = self.atlas["meta"]
        self.assertEqual(meta["n_finite_classes"], 104)
        self.assertEqual(meta["n_general_classes"], 105)
        self.assertEqual(meta["n_open_general_finite_true"], 16)
        self.assertEqual(meta["still_missing_kb"], [])

    def test_track5_r5_and_f11_witnesses(self) -> None:
        r5 = [[(2 * x + 4 * y) % 5 for y in range(5)] for x in range(5)]
        f11 = [[(10 * x + 2 * y) % 11 for y in range(11)] for x in range(11)]
        self.assertTrue(is_shelf(r5))
        self.assertTrue(is_shelf(f11))
        # F11 is strictly non-involutory: 0 |> (0 |> 1) = 4 != 1
        self.assertNotEqual(f11[0][f11[0][1]], 1)

    def test_cross_engine_reports_consistent(self) -> None:
        sk = json.loads((ROOT / "results" / "six_kernels_report.json").read_text(encoding="utf-8"))
        self.assertTrue(sk["all_passed"])
        self.assertGreaterEqual(sk["stats"]["total_lean_theorems"], 12000)

        rr = json.loads((ROOT / "results" / "rust_verify_report.json").read_text(encoding="utf-8"))
        self.assertTrue(rr["all_passed"])
        self.assertEqual(rr["true_pairs"], 69069)
        self.assertEqual(rr["false_pairs"], 99031)

    def test_prop_check_qybe_and_isomorphism_invariance(self) -> None:
        """Property-based check (`prop_check`) across 200 deterministic random magmas."""
        import random
        rng = random.Random(20261203)
        for _ in range(200):
            n = rng.choice([2, 3, 4])
            tbl = [[rng.randrange(n) for _ in range(n)] for _ in range(n)]
            # Metamorphic / isomorphism invariance: relabel elements by a random permutation
            perm = list(range(n))
            rng.shuffle(perm)
            inv = [0] * n
            for i, p in enumerate(perm):
                inv[p] = i
            iso = [[perm[tbl[inv[x]][inv[y]]] for y in range(n)] for x in range(n)]
            self.assertEqual(is_shelf(tbl), is_shelf(iso))
            # QYBE <-> IsShelf triple equivalence
            x, y, z = rng.randrange(n), rng.randrange(n), rng.randrange(n)
            ld_ok = tbl[x][tbl[y][z]] == tbl[tbl[x][y]][tbl[x][z]]
            a1, b1 = tbl[x][y], x
            b2, c1 = tbl[b1][z], b1
            a2, b3 = tbl[a1][b2], a1
            y1, z1 = tbl[y][z], y
            x1, y2 = tbl[x][y1], x
            y3, z2 = tbl[y2][z1], y2
            self.assertEqual(ld_ok, (a2, b3, c1) == (x1, y3, z2))


if __name__ == "__main__":
    unittest.main(verbosity=2)
