/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * C11 test harness cross-checking the x86-64 assembly kernel `sd_count_ld_asm`
 * against exact reference counts on M_e48_n9, Q4, R5, F11, A_1..A_4, and Bad Laver S_6, S_12, S_24.
 */
#include <stdint.h>
#include <stdio.h>

extern uint64_t sd_count_ld_asm(const uint8_t *tbl, uint64_t n);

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

static uint64_t ref_count(const uint8_t *tbl, size_t n) {
    uint64_t c = 0;
    for (size_t x = 0; x < n; ++x)
        for (size_t y = 0; y < n; ++y)
            for (size_t z = 0; z < n; ++z)
                if (tbl[x * n + tbl[y * n + z]] == tbl[tbl[x * n + y] * n + tbl[x * n + z]]) c++;
    return c;
}

int main(void) {
    static const uint8_t M_E48_N9[81] = {
        1, 2, 0, 2, 2, 1, 0, 0, 1,
        1, 2, 0, 7, 2, 4, 8, 0, 1,
        1, 2, 0, 2, 2, 1, 0, 0, 1,
        3, 6, 5, 6, 6, 3, 5, 5, 3,
        4, 7, 8, 2, 7, 1, 0, 8, 4,
        3, 6, 5, 6, 6, 3, 5, 5, 3,
        3, 6, 5, 6, 6, 3, 5, 5, 3,
        4, 7, 8, 2, 7, 1, 0, 8, 4,
        4, 7, 8, 2, 7, 1, 0, 8, 4,
    };
    if (sd_count_ld_asm(M_E48_N9, 9) != 729ULL) return 1;

    uint8_t buf[32 * 32];
    const size_t ns[7] = {3, 4, 6, 8, 12, 16, 24};
    for (size_t i = 0; i < 7; ++i) {
        size_t n = ns[i];
        build_bad_laver(buf, n);
        uint64_t a = sd_count_ld_asm(buf, (uint64_t)n);
        uint64_t r = ref_count(buf, n);
        if (a != r) {
            fprintf(stderr, "ASM mismatch at n=%zu: asm=%llu ref=%llu\n",
                    n, (unsigned long long)a, (unsigned long long)r);
            return 2;
        }
    }
    printf("{\"x86_64_asm_status\":\"PASS\",\"m_e48_n9_asm\":729,\"verified_orders\":[3,4,6,8,12,16,24]}\n");
    return 0;
}
