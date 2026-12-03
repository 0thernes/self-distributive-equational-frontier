/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Strict ISO C11 verifier (-std=c11 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow)
 * for the Chiral Self-Distributive Equational Frontier.
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static const uint8_t M_E48_N9[9][9] = {
    {1, 2, 0, 2, 2, 1, 0, 0, 1},
    {1, 2, 0, 7, 2, 4, 8, 0, 1},
    {1, 2, 0, 2, 2, 1, 0, 0, 1},
    {3, 6, 5, 6, 6, 3, 5, 5, 3},
    {4, 7, 8, 2, 7, 1, 0, 8, 4},
    {3, 6, 5, 6, 6, 3, 5, 5, 3},
    {3, 6, 5, 6, 6, 3, 5, 5, 3},
    {4, 7, 8, 2, 7, 1, 0, 8, 4},
    {4, 7, 8, 2, 7, 1, 0, 8, 4},
};

static const uint8_t NON_MEDIAL_Q4[4][4] = {
    {0, 1, 3, 2},
    {0, 1, 2, 3},
    {3, 1, 2, 0},
    {2, 1, 0, 3},
};

static uint64_t count_ld_triples_u8(const uint8_t *tbl, size_t n) {
    uint64_t ok = 0;
    for (size_t x = 0; x < n; ++x) {
        const size_t rx = x * n;
        for (size_t y = 0; y < n; ++y) {
            const size_t ry = y * n;
            const size_t rxy = (size_t)tbl[rx + y] * n;
            for (size_t z = 0; z < n; ++z) {
                uint8_t lhs = tbl[rx + (size_t)tbl[ry + z]];
                uint8_t rhs = tbl[rxy + (size_t)tbl[rx + z]];
                if (lhs == rhs) {
                    ok++;
                }
            }
        }
    }
    return ok;
}

static void build_bad_laver(uint8_t *tbl, size_t n) {
    for (size_t y = 0; y < n; ++y) {
        tbl[(n - 1) * n + y] = (uint8_t)y;
    }
    for (size_t step = 1; step < n; ++step) {
        size_t x = (n - 1) - step;
        tbl[x * n + 0] = (uint8_t)(x + 1);
        for (size_t y = 1; y < n; ++y) {
            uint8_t prev = tbl[x * n + (y - 1)];
            tbl[x * n + y] = tbl[(size_t)prev * n + (x + 1)];
        }
    }
}

static bool check_e48_n9(void) {
    for (size_t x = 0; x < 9; ++x) {
        for (size_t y = 0; y < 9; ++y) {
            uint8_t rhs = M_E48_N9[x][M_E48_N9[x][M_E48_N9[y][x]]];
            if ((uint8_t)x != rhs) return false;
        }
    }
    return true;
}

static bool check_e374_n9(void) {
    for (size_t x = 0; x < 9; ++x) {
        for (size_t y = 0; y < 9; ++y) {
            if (M_E48_N9[x][y] != M_E48_N9[M_E48_N9[x][x]][y]) return false;
        }
    }
    return true;
}

static bool check_quandle_e677_e255(const uint8_t *tbl, size_t n) {
    uint64_t total = (uint64_t)n * (uint64_t)n * (uint64_t)n;
    if (count_ld_triples_u8(tbl, n) != total) return false;
    for (size_t x = 0; x < n; ++x) {
        if (tbl[x * n + x] != (uint8_t)x) return false;
        uint8_t xx = tbl[x * n + x];
        if (tbl[(size_t)xx * n + (size_t)xx] != (uint8_t)x) return false;
        for (size_t y = 0; y < n; ++y) {
            uint8_t t1 = tbl[y * n + x];
            uint8_t t2 = tbl[(size_t)t1 * n + y];
            uint8_t t3 = tbl[x * n + (size_t)t2];
            uint8_t rhs = tbl[y * n + (size_t)t3];
            if (rhs != (uint8_t)x) return false;
        }
    }
    return true;
}

int main(void) {
    /* 1. M_e48_n9 exact order-9 countermodel */
    if (count_ld_triples_u8(&M_E48_N9[0][0], 9) != 729ULL) {
        fprintf(stderr, "FAIL: M_e48_n9 is not a shelf\n");
        return 1;
    }
    if (!check_e48_n9() || check_e374_n9()) {
        fprintf(stderr, "FAIL: M_e48_n9 E48/E374 separation failed\n");
        return 1;
    }

    /* 2. Minimal non-medial quandle Q4 */
    if (count_ld_triples_u8(&NON_MEDIAL_Q4[0][0], 4) != 64ULL) {
        fprintf(stderr, "FAIL: Q4 not shelf\n");
        return 1;
    }
    if (NON_MEDIAL_Q4[NON_MEDIAL_Q4[0][2]][NON_MEDIAL_Q4[1][3]] ==
        NON_MEDIAL_Q4[NON_MEDIAL_Q4[0][1]][NON_MEDIAL_Q4[2][3]]) {
        fprintf(stderr, "FAIL: Q4 expected non-medial witness (0,2,1,3)\n");
        return 1;
    }

    /* 3. Dihedral R5 and Alexander F11 for Track 5 (LD + E677 -> Idem + E255) */
    uint8_t r5[25];
    for (size_t x = 0; x < 5; ++x)
        for (size_t y = 0; y < 5; ++y)
            r5[x * 5 + y] = (uint8_t)((2 * x + 4 * y) % 5);
    if (!check_quandle_e677_e255(r5, 5)) {
        fprintf(stderr, "FAIL: R5 check failed\n");
        return 1;
    }

    uint8_t f11[121];
    for (size_t x = 0; x < 11; ++x)
        for (size_t y = 0; y < 11; ++y)
            f11[x * 11 + y] = (uint8_t)((10 * x + 2 * y) % 11);
    if (!check_quandle_e677_e255(f11, 11)) {
        fprintf(stderr, "FAIL: F11 check failed\n");
        return 1;
    }

    /* 4. Classical Laver tables A_1..A_5 and Bad Laver 2-adic bands up to n = 64 */
    uint8_t buf[64 * 64];
    const size_t powers[6] = {1, 2, 4, 8, 16, 32};
    for (size_t i = 0; i < 6; ++i) {
        size_t p = powers[i];
        build_bad_laver(buf, p);
        uint64_t expected = (uint64_t)p * (uint64_t)p * (uint64_t)p;
        if (count_ld_triples_u8(buf, p) != expected) {
            fprintf(stderr, "FAIL: Classical Laver A (n=%zu) failed LD\n", p);
            return 1;
        }
    }

    const size_t band3[4] = {6, 12, 24, 48};
    uint64_t band3_counts[4] = {0, 0, 0, 0};
    for (size_t i = 0; i < 4; ++i) {
        size_t n = band3[i];
        build_bad_laver(buf, n);
        uint64_t c = count_ld_triples_u8(buf, n);
        uint64_t tot = (uint64_t)n * (uint64_t)n * (uint64_t)n;
        if (c * 3ULL < tot * 2ULL) {
            fprintf(stderr, "FAIL: S_%zu violated 2/3 lower bound\n", n);
            return 1;
        }
        band3_counts[i] = c;
    }

    for (size_t odd = 3; odd <= 63; odd += 2) {
        build_bad_laver(buf, odd);
        uint8_t lhs = buf[(odd - 3) * odd + (size_t)buf[(odd - 1) * odd + 0]];
        uint8_t rhs = buf[(size_t)buf[(odd - 3) * odd + (odd - 1)] * odd + (size_t)buf[(odd - 3) * odd + 0]];
        if (lhs == rhs) {
            fprintf(stderr, "FAIL: Odd S_%zu did not fail at (n-3,n-1,0)\n", odd);
            return 1;
        }
    }

    printf("{\"c11_status\":\"PASS\",\"m_e48_n9_ld\":729,\"q4_ld\":64,\"r5_e677\":true,\"f11_e677\":true,\"bad_laver_3x2k\":{\"6\":%llu,\"12\":%llu,\"24\":%llu,\"48\":%llu},\"odd_3_to_63_refuted\":true}\n",
           (unsigned long long)band3_counts[0],
           (unsigned long long)band3_counts[1],
           (unsigned long long)band3_counts[2],
           (unsigned long long)band3_counts[3]);
    return 0;
}
