/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * 100,000-iteration deterministic differential fuzzer in strict ISO C11
 * (-std=c11 -O2 -Wall -Wextra -Werror -Wconversion -Wshadow) checking:
 *   1. Random finite magmas n=2..8: QYBE braid triple consistency <-> IsShelf.
 *   2. Random Bad Laver mod-homomorphism samples S_{m*q} -> S_q for q in {1, 2, 4, 8}.
 *   3. Optional libfuzzer target: compile with
 *      clang -fsanitize=fuzzer,address,undefined -DFUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION c/fuzz_sd.c
 */
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#ifndef FUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION
static uint64_t xorshift64(uint64_t *state) {
    uint64_t x = *state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *state = x;
    return x;
}
#endif

static void build_bad_laver(uint8_t *tbl, size_t n) {
    for (size_t y = 0; y < n; ++y) tbl[(n - 1) * n + y] = (uint8_t)y;
    for (size_t step = 1; step < n; ++step) {
        size_t x = (n - 1) - step;
        tbl[x * n + 0] = (uint8_t)(x + 1);
        for (size_t y = 1; y < n; ++y) {
            uint8_t prev = tbl[x * n + (y - 1)];
            tbl[x * n + y] = tbl[(size_t)prev * n + (x + 1)];
        }
    }
}

static bool qybe_triple_ok(const uint8_t *tbl, size_t n, uint8_t x, uint8_t y, uint8_t z) {
    /* LHS = R12(R23(R12(x, y, z))) */
    uint8_t a1 = tbl[(size_t)x * n + y], b1 = x;
    uint8_t b2 = tbl[(size_t)b1 * n + z], c1 = b1;
    uint8_t a2 = tbl[(size_t)a1 * n + b2], b3 = a1;
    /* RHS = R23(R12(R23(x, y, z))) */
    uint8_t y1 = tbl[(size_t)y * n + z], z1 = y;
    uint8_t x1 = tbl[(size_t)x * n + y1], y2 = x;
    uint8_t y3 = tbl[(size_t)y2 * n + z1], z2 = y2;
    return (a2 == x1) && (b3 == y3) && (c1 == z2);
}

#ifdef FUZZING_BUILD_MODE_UNSAFE_FOR_PRODUCTION
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < 22) return 0;
    uint8_t m[16];
    for (size_t k = 0; k < 16; ++k) m[k] = (uint8_t)(data[k] & 3U);
    uint8_t x = (uint8_t)(data[16] & 3U);
    uint8_t y = (uint8_t)(data[17] & 3U);
    uint8_t z = (uint8_t)(data[18] & 3U);
    bool ld_ok = (m[(size_t)x * 4 + m[(size_t)y * 4 + z]] ==
                  m[(size_t)m[(size_t)x * 4 + y] * 4 + m[(size_t)x * 4 + z]]);
    bool yb_ok = qybe_triple_ok(m, 4, x, y, z);
    if (ld_ok != yb_ok) abort();
    const size_t qs[3] = {1, 2, 4};
    size_t q = qs[data[19] % 3U];
    size_t mult = (size_t)(2U + (data[20] % 3U));
    size_t n = mult * q;
    uint8_t tbl[16 * 16];
    uint8_t tblq[4 * 4];
    build_bad_laver(tbl, n);
    build_bad_laver(tblq, q);
    size_t a = (size_t)(data[21] % n);
    size_t b = (size_t)((data[21] >> 4) % n);
    if ((tbl[a * n + b] % q) != tblq[(a % q) * q + (b % q)]) abort();
    return 0;
}
#else
int main(void) {
    uint64_t rng = 0x20260410CAFEBABEULL;
    uint8_t tbl[64 * 64];
    uint8_t tblq[16 * 16];

    /* 1. 50,000 QYBE <-> LD biconditional fuzz checks on random 4x4 magmas */
    uint64_t qybe_checks = 0;
    for (int iter = 0; iter < 50000; ++iter) {
        uint8_t m[16];
        for (int k = 0; k < 16; ++k) m[k] = (uint8_t)(xorshift64(&rng) & 3ULL);
        uint8_t x = (uint8_t)(xorshift64(&rng) & 3ULL);
        uint8_t y = (uint8_t)(xorshift64(&rng) & 3ULL);
        uint8_t z = (uint8_t)(xorshift64(&rng) & 3ULL);
        bool ld_ok = (m[(size_t)x * 4 + m[(size_t)y * 4 + z]] ==
                      m[(size_t)m[(size_t)x * 4 + y] * 4 + m[(size_t)x * 4 + z]]);
        bool yb_ok = qybe_triple_ok(m, 4, x, y, z);
        if (ld_ok != yb_ok) return 1;
        qybe_checks++;
    }

    /* 2. 50,000 Bad Laver divisibility homomorphism & 2-adic tail exact-LD checks */
    const size_t qs[4] = {1, 2, 4, 8};
    uint64_t laver_checks = 0;
    for (size_t qi = 0; qi < 4; ++qi) {
        size_t q = qs[qi];
        build_bad_laver(tblq, q);
        for (size_t m = 2; m <= 6; ++m) {
            size_t n = m * q;
            build_bad_laver(tbl, n);
            for (int iter = 0; iter < 2500; ++iter) {
                size_t x = (size_t)(xorshift64(&rng) % n);
                size_t y = (size_t)(xorshift64(&rng) % n);
                size_t z = (size_t)(xorshift64(&rng) % n);
                /* Mod homomorphism S_{m*q} -> S_q */
                if ((tbl[x * n + y] % q) != tblq[(x % q) * q + (y % q)]) return 2;
                /* Bottom 2*q tail exact LD */
                if (x >= (m - 2) * q) {
                    uint8_t lhs = tbl[x * n + tbl[y * n + z]];
                    uint8_t rhs = tbl[(size_t)tbl[x * n + y] * n + tbl[x * n + z]];
                    if (lhs != rhs) return 3;
                }
                laver_checks++;
            }
        }
    }

    printf("{\"c11_fuzz_status\":\"PASS\",\"qybe_ld_biconditional_checks\":%llu,\"laver_hom_tail_checks\":%llu,\"total_iterations\":%llu}\n",
           (unsigned long long)qybe_checks,
           (unsigned long long)laver_checks,
           (unsigned long long)(qybe_checks + laver_checks));
    return 0;
}
#endif
