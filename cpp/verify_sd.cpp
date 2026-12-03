// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// ISO C++20 compile-time constexpr + runtime verifier (-std=c++20 -O2 -Wall -Wextra -Werror)
#include <array>
#include <cstdint>
#include <iostream>

namespace sd {

template <std::size_t N>
using Table = std::array<std::array<uint8_t, N>, N>;

constexpr Table<9> M_E48_N9 = {{
    {{1, 2, 0, 2, 2, 1, 0, 0, 1}},
    {{1, 2, 0, 7, 2, 4, 8, 0, 1}},
    {{1, 2, 0, 2, 2, 1, 0, 0, 1}},
    {{3, 6, 5, 6, 6, 3, 5, 5, 3}},
    {{4, 7, 8, 2, 7, 1, 0, 8, 4}},
    {{3, 6, 5, 6, 6, 3, 5, 5, 3}},
    {{3, 6, 5, 6, 6, 3, 5, 5, 3}},
    {{4, 7, 8, 2, 7, 1, 0, 8, 4}},
    {{4, 7, 8, 2, 7, 1, 0, 8, 4}},
}};

constexpr Table<4> NON_MEDIAL_Q4 = {{
    {{0, 1, 3, 2}},
    {{0, 1, 2, 3}},
    {{3, 1, 2, 0}},
    {{2, 1, 0, 3}},
}};

template <std::size_t N>
constexpr bool is_shelf(const Table<N>& t) {
    for (std::size_t x = 0; x < N; ++x)
        for (std::size_t y = 0; y < N; ++y)
            for (std::size_t z = 0; z < N; ++z)
                if (t[x][t[y][z]] != t[t[x][y]][t[x][z]]) return false;
    return true;
}

template <std::size_t N>
constexpr bool satisfies_e48(const Table<N>& t) {
    for (std::size_t x = 0; x < N; ++x)
        for (std::size_t y = 0; y < N; ++y)
            if (x != t[x][t[x][t[y][x]]]) return false;
    return true;
}

template <std::size_t N>
constexpr bool satisfies_e374(const Table<N>& t) {
    for (std::size_t x = 0; x < N; ++x)
        for (std::size_t y = 0; y < N; ++y)
            if (t[x][y] != t[t[x][x]][y]) return false;
    return true;
}

template <std::size_t N>
constexpr bool satisfies_medial(const Table<N>& t) {
    for (std::size_t x = 0; x < N; ++x)
        for (std::size_t y = 0; y < N; ++y)
            for (std::size_t z = 0; z < N; ++z)
                for (std::size_t w = 0; w < N; ++w)
                    if (t[t[x][y]][t[z][w]] != t[t[x][z]][t[y][w]]) return false;
    return true;
}

template <std::size_t N>
constexpr Table<N> make_bad_laver() {
    Table<N> t{};
    for (std::size_t y = 0; y < N; ++y) t[N - 1][y] = static_cast<uint8_t>(y);
    for (std::size_t step = 1; step < N; ++step) {
        std::size_t x = (N - 1) - step;
        t[x][0] = static_cast<uint8_t>(x + 1);
        for (std::size_t y = 1; y < N; ++y) {
            t[x][y] = t[t[x][y - 1]][x + 1];
        }
    }
    return t;
}

template <std::size_t N>
constexpr std::uint64_t count_ld(const Table<N>& t) {
    std::uint64_t ok = 0;
    for (std::size_t x = 0; x < N; ++x)
        for (std::size_t y = 0; y < N; ++y)
            for (std::size_t z = 0; z < N; ++z)
                if (t[x][t[y][z]] == t[t[x][y]][t[x][z]]) ++ok;
    return ok;
}

// Compile-time static_assert verification directly inside the C++20 compiler!
static_assert(is_shelf(M_E48_N9), "M_E48_N9 must be a shelf");
static_assert(satisfies_e48(M_E48_N9), "M_E48_N9 must satisfy E48");
static_assert(!satisfies_e374(M_E48_N9), "M_E48_N9 must refute E374");
static_assert(is_shelf(NON_MEDIAL_Q4), "NON_MEDIAL_Q4 must be a shelf");
static_assert(!satisfies_medial(NON_MEDIAL_Q4), "NON_MEDIAL_Q4 must be non-medial");
static_assert(is_shelf(make_bad_laver<2>()), "A_1 must be LD");
static_assert(is_shelf(make_bad_laver<4>()), "A_2 must be LD");
static_assert(is_shelf(make_bad_laver<8>()), "A_3 must be LD");
static_assert(is_shelf(make_bad_laver<16>()), "A_4 must be LD");
static_assert(!is_shelf(make_bad_laver<3>()), "S_3 must fail LD");
static_assert(!is_shelf(make_bad_laver<5>()), "S_5 must fail LD");
static_assert(count_ld(make_bad_laver<6>()) * 3 >= 2 * 6 * 6 * 6, "S_6 must satisfy f(6) >= 2/3");
static_assert(count_ld(make_bad_laver<12>()) * 3 >= 2 * 12 * 12 * 12, "S_12 must satisfy f(12) >= 2/3");

} // namespace sd

int main() {
    constexpr auto s6 = sd::count_ld(sd::make_bad_laver<6>());
    constexpr auto s12 = sd::count_ld(sd::make_bad_laver<12>());
    std::cout << "{\"cpp20_constexpr_status\":\"PASS\",\"s6_ld\":" << s6
              << ",\"s12_ld\":" << s12 << ",\"m_e48_n9_constexpr\":true}\n";
    return 0;
}
