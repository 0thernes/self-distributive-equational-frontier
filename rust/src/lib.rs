// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
#![forbid(unsafe_code)]
//! Independent pure-Rust verifier library for the Chiral Self-Distributive Equational Universe.

/// Exact order-9 CaDiCaL shelf countermodel separating E48 from E374.
pub const M_E48_N9: [[u8; 9]; 9] = [
    [1, 2, 0, 2, 2, 1, 0, 0, 1],
    [1, 2, 0, 7, 2, 4, 8, 0, 1],
    [1, 2, 0, 2, 2, 1, 0, 0, 1],
    [3, 6, 5, 6, 6, 3, 5, 5, 3],
    [4, 7, 8, 2, 7, 1, 0, 8, 4],
    [3, 6, 5, 6, 6, 3, 5, 5, 3],
    [3, 6, 5, 6, 6, 3, 5, 5, 3],
    [4, 7, 8, 2, 7, 1, 0, 8, 4],
    [4, 7, 8, 2, 7, 1, 0, 8, 4],
];

/// Exact order-4 minimal non-medial involutory quandle.
pub const NON_MEDIAL_Q4: [[u8; 4]; 4] = [
    [0, 1, 3, 2],
    [0, 1, 2, 3],
    [3, 1, 2, 0],
    [2, 1, 0, 3],
];

/// Count exact left self-distributive triples `(x, y, z)` in an `n x n` flat Cayley table.
pub fn count_ld_triples(tbl: &[u16], n: usize) -> u64 {
    let mut ok: u64 = 0;
    for x in 0..n {
        let rx = x * n;
        for y in 0..n {
            let ry = y * n;
            let rxy = usize::from(tbl[rx + y]) * n;
            for z in 0..n {
                let lhs = tbl[rx + usize::from(tbl[ry + z])];
                let rhs = tbl[rxy + usize::from(tbl[rx + z])];
                if lhs == rhs {
                    ok += 1;
                }
            }
        }
    }
    ok
}

/// Test whether an `n x n` flat Cayley table satisfies Left Self-Distributivity (`IsShelf`).
pub fn is_shelf(tbl: &[u16], n: usize) -> bool {
    let total = (n as u64) * (n as u64) * (n as u64);
    count_ld_triples(tbl, n) == total
}

/// Build the classical/Bad Laver table `S_n` (0-indexed: bottom row `n-1` is `y mod n`).
pub fn build_bad_laver(n: usize) -> Vec<u16> {
    assert!(n >= 1);
    let mut tbl = vec![0u16; n * n];
    for y in 0..n {
        tbl[(n - 1) * n + y] = y as u16;
    }
    for step in 1..n {
        let x = (n - 1) - step;
        tbl[x * n] = (x + 1) as u16;
        for y in 1..n {
            let prev = usize::from(tbl[x * n + (y - 1)]);
            tbl[x * n + y] = tbl[prev * n + (x + 1)];
        }
    }
    tbl
}

/// Build the order-5 dihedral quandle `R_5`: `x |> y = (2x + 4y) mod 5`.
pub fn build_dihedral_r5() -> Vec<u16> {
    let mut t = vec![0u16; 25];
    for x in 0..5 {
        for y in 0..5 {
            t[x * 5 + y] = ((2 * x + 4 * y) % 5) as u16;
        }
    }
    t
}

/// Build the order-11 non-involutory Alexander quandle `F_11`: `x |> y = (10x + 2y) mod 11`.
pub fn build_alexander_f11() -> Vec<u16> {
    let mut t = vec![0u16; 121];
    for x in 0..11 {
        for y in 0..11 {
            t[x * 11 + y] = ((10 * x + 2 * y) % 11) as u16;
        }
    }
    t
}

/// Check `E677`: `x = y |> (x |> ((y |> x) |> y))`.
pub fn satisfies_e677(tbl: &[u16], n: usize) -> bool {
    for x in 0..n {
        for y in 0..n {
            let t1 = usize::from(tbl[y * n + x]);
            let t2 = usize::from(tbl[t1 * n + y]);
            let t3 = usize::from(tbl[x * n + t2]);
            let rhs = usize::from(tbl[y * n + t3]);
            if rhs != x {
                return false;
            }
        }
    }
    true
}

/// Check `E255`: `x = (x |> x) |> (x |> x)`.
pub fn satisfies_e255(tbl: &[u16], n: usize) -> bool {
    for x in 0..n {
        let xx = usize::from(tbl[x * n + x]);
        if usize::from(tbl[xx * n + xx]) != x {
            return false;
        }
    }
    true
}

/// Check mediality `(x |> y) |> (z |> w) = (x |> z) |> (y |> w)`.
pub fn satisfies_medial(tbl: &[u16], n: usize) -> bool {
    for x in 0..n {
        for y in 0..n {
            let xy = usize::from(tbl[x * n + y]);
            for z in 0..n {
                let xz = usize::from(tbl[x * n + z]);
                for w in 0..n {
                    let zw = usize::from(tbl[z * n + w]);
                    let yw = usize::from(tbl[y * n + w]);
                    if tbl[xy * n + zw] != tbl[xz * n + yw] {
                        return false;
                    }
                }
            }
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_m_e48_n9_separation() {
        let flat: Vec<u16> = M_E48_N9.iter().flatten().map(|&v| u16::from(v)).collect();
        assert!(is_shelf(&flat, 9));
        for x in 0..9 {
            for y in 0..9 {
                let rhs = M_E48_N9[x][usize::from(M_E48_N9[x][usize::from(M_E48_N9[y][x])])];
                assert_eq!(usize::from(rhs), x);
            }
        }
        assert_ne!(M_E48_N9[1][3], M_E48_N9[usize::from(M_E48_N9[1][1])][3]);
    }

    #[test]
    fn test_non_medial_q4() {
        let flat: Vec<u16> = NON_MEDIAL_Q4.iter().flatten().map(|&v| u16::from(v)).collect();
        assert!(is_shelf(&flat, 4));
        assert!(!satisfies_medial(&flat, 4));
    }

    #[test]
    fn test_r5_and_f11_e677() {
        let r5 = build_dihedral_r5();
        let f11 = build_alexander_f11();
        assert!(is_shelf(&r5, 5) && satisfies_e677(&r5, 5) && satisfies_e255(&r5, 5));
        assert!(is_shelf(&f11, 11) && satisfies_e677(&f11, 11) && satisfies_e255(&f11, 11));
    }

    #[test]
    fn test_bad_laver_2adic_and_odd() {
        for p in [1usize, 2, 4, 8, 16, 32] {
            let t = build_bad_laver(p);
            assert!(is_shelf(&t, p));
        }
        for n in [6usize, 12, 24, 48] {
            let t = build_bad_laver(n);
            let c = count_ld_triples(&t, n);
            let tot = (n as u64) * (n as u64) * (n as u64);
            assert!(c * 3 >= tot * 2);
        }
        for odd in (3usize..=31).step_by(2) {
            let t = build_bad_laver(odd);
            assert!(!is_shelf(&t, odd));
        }
    }
}
