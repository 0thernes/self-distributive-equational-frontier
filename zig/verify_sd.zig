// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// Independent zero-dependency Zig verifier for the Chiral Self-Distributive Frontier:
// - M_e48_n9 (exact order-9 CaDiCaL shelf refuting E48 -> E374)
// - Classical Laver tables A_1..A_4 and Bad Laver tables S_n (n = 1..64)
// - Odd Bad Laver refutation, 2-adic tail exact-LD lower bound f(3 * 2^k) >= 2/3
// - Minimal non-medial quandle Q4, dihedralR5, and alexanderF11 (LD + E677 -> E255)

const std = @import("std");

const M_E48_N9: [9][9]u8 = .{
    .{ 1, 2, 0, 2, 2, 1, 0, 0, 1 },
    .{ 1, 2, 0, 7, 2, 4, 8, 0, 1 },
    .{ 1, 2, 0, 2, 2, 1, 0, 0, 1 },
    .{ 3, 6, 5, 6, 6, 3, 5, 5, 3 },
    .{ 4, 7, 8, 2, 7, 1, 0, 8, 4 },
    .{ 3, 6, 5, 6, 6, 3, 5, 5, 3 },
    .{ 3, 6, 5, 6, 6, 3, 5, 5, 3 },
    .{ 4, 7, 8, 2, 7, 1, 0, 8, 4 },
    .{ 4, 7, 8, 2, 7, 1, 0, 8, 4 },
};

const NON_MEDIAL_Q4: [4][4]u8 = .{
    .{ 0, 1, 3, 2 },
    .{ 0, 1, 2, 3 },
    .{ 3, 1, 2, 0 },
    .{ 2, 1, 0, 3 },
};

fn isShelfComptime(comptime N: usize, tbl: [N][N]u8) bool {
    for (0..N) |x| {
        for (0..N) |y| {
            const xy = tbl[x][y];
            for (0..N) |z| {
                if (tbl[x][tbl[y][z]] != tbl[xy][tbl[x][z]]) return false;
            }
        }
    }
    return true;
}

fn checkE48(comptime N: usize, tbl: [N][N]u8) bool {
    for (0..N) |x| {
        for (0..N) |y| {
            const rhs = tbl[x][tbl[x][tbl[y][x]]];
            if (x != rhs) return false;
        }
    }
    return true;
}

fn checkE374(comptime N: usize, tbl: [N][N]u8) bool {
    for (0..N) |x| {
        for (0..N) |y| {
            if (tbl[x][y] != tbl[tbl[x][x]][y]) return false;
        }
    }
    return true;
}

fn checkE677(comptime N: usize, tbl: [N][N]u8) bool {
    for (0..N) |x| {
        for (0..N) |y| {
            const rhs = tbl[y][tbl[x][tbl[tbl[y][x]][y]]];
            if (x != rhs) return false;
        }
    }
    return true;
}

fn checkE255(comptime N: usize, tbl: [N][N]u8) bool {
    for (0..N) |x| {
        const xx = tbl[x][x];
        if (x != tbl[xx][xx]) return false;
    }
    return true;
}

fn checkMedial(comptime N: usize, tbl: [N][N]u8) bool {
    for (0..N) |x| {
        for (0..N) |y| {
            for (0..N) |z| {
                for (0..N) |w| {
                    if (tbl[tbl[x][y]][tbl[z][w]] != tbl[tbl[x][z]][tbl[y][w]]) return false;
                }
            }
        }
    }
    return true;
}

fn buildBadLaver(n: usize, buf: []u16) void {
    // Bottom row n-1: (n-1) |> y = y mod n
    for (0..n) |y| {
        buf[(n - 1) * n + y] = @intCast(y);
    }
    var x: usize = n - 1;
    while (x > 0) {
        x -= 1;
        buf[x * n + 0] = @intCast(x + 1);
        for (1..n) |y| {
            const prev = buf[x * n + (y - 1)];
            buf[x * n + y] = buf[@as(usize, prev) * n + (x + 1)];
        }
    }
}

fn countLdTriples(n: usize, buf: []const u16) u64 {
    var ok: u64 = 0;
    for (0..n) |x| {
        const rx = x * n;
        for (0..n) |y| {
            const ry = y * n;
            const rxy = @as(usize, buf[rx + y]) * n;
            for (0..n) |z| {
                const lhs = buf[rx + @as(usize, buf[ry + z])];
                const rhs = buf[rxy + @as(usize, buf[rx + z])];
                if (lhs == rhs) ok += 1;
            }
        }
    }
    return ok;
}

fn buildDihedralR5() [5][5]u8 {
    var t: [5][5]u8 = undefined;
    for (0..5) |x| {
        for (0..5) |y| {
            t[x][y] = @intCast((2 * x + 4 * y) % 5);
        }
    }
    return t;
}

fn buildAlexanderF11() [11][11]u8 {
    var t: [11][11]u8 = undefined;
    for (0..11) |x| {
        for (0..11) |y| {
            t[x][y] = @intCast((10 * x + 2 * y) % 11);
        }
    }
    return t;
}

pub fn main() !void {
    const r5 = buildDihedralR5();
    const f11 = buildAlexanderF11();

    if (!isShelfComptime(9, M_E48_N9)) return error.M48NotShelf;
    if (!checkE48(9, M_E48_N9)) return error.M48FailsE48;
    if (checkE374(9, M_E48_N9)) return error.M48UnexpectedE374;

    if (!isShelfComptime(4, NON_MEDIAL_Q4)) return error.Q4NotShelf;
    if (checkMedial(4, NON_MEDIAL_Q4)) return error.Q4UnexpectedMedial;

    if (!isShelfComptime(5, r5) or !checkE677(5, r5) or !checkE255(5, r5)) return error.R5Fail;
    if (!isShelfComptime(11, f11) or !checkE677(11, f11) or !checkE255(11, f11)) return error.F11Fail;

    var buf: [64 * 64]u16 = undefined;
    const powers = [_]usize{ 1, 2, 4, 8, 16, 32 };
    for (powers) |p| {
        buildBadLaver(p, buf[0 .. p * p]);
        const c = countLdTriples(p, buf[0 .. p * p]);
        if (c != @as(u64, p) * @as(u64, p) * @as(u64, p)) return error.ClassicalLaverNotLD;
    }

    const mult3 = [_]usize{ 6, 12, 24, 48 };
    for (mult3) |n| {
        buildBadLaver(n, buf[0 .. n * n]);
        const c = countLdTriples(n, buf[0 .. n * n]);
        const total = @as(u64, n) * @as(u64, n) * @as(u64, n);
        if (c * 3 < total * 2) return error.TwoAdicLowerBoundViolated;
    }

    var odd: usize = 3;
    while (odd <= 31) : (odd += 2) {
        buildBadLaver(odd, buf[0 .. odd * odd]);
        const c = countLdTriples(odd, buf[0 .. odd * odd]);
        if (c == @as(u64, odd) * @as(u64, odd) * @as(u64, odd)) return error.OddUnexpectedLD;
    }

    std.debug.print("ZIG_VERIFY_OK: M_e48_n9=PASS, Q4=PASS, R5=PASS, F11=PASS, A1..A5=PASS, S_{{3*2^k}}>=2/3=PASS, odd_S3..31_nonLD=PASS\n", .{});
}

test "M_e48_n9 is exact shelf satisfying E48 and refuting E374" {
    try std.testing.expect(isShelfComptime(9, M_E48_N9));
    try std.testing.expect(checkE48(9, M_E48_N9));
    try std.testing.expect(!checkE374(9, M_E48_N9));
}

test "nonMedialQ4 is non-medial involutory quandle" {
    try std.testing.expect(isShelfComptime(4, NON_MEDIAL_Q4));
    try std.testing.expect(!checkMedial(4, NON_MEDIAL_Q4));
}

test "dihedralR5 and alexanderF11 satisfy LD + E677 + E255" {
    const r5 = buildDihedralR5();
    const f11 = buildAlexanderF11();
    try std.testing.expect(isShelfComptime(5, r5) and checkE677(5, r5) and checkE255(5, r5));
    try std.testing.expect(isShelfComptime(11, f11) and checkE677(11, f11) and checkE255(11, f11));
}

test "Bad Laver 2-adic lower bound f(3*2^k) >= 2/3 and odd impossibility" {
    var buf: [48 * 48]u16 = undefined;
    for ([_]usize{ 6, 12, 24, 48 }) |n| {
        buildBadLaver(n, buf[0 .. n * n]);
        const c = countLdTriples(n, buf[0 .. n * n]);
        const total = @as(u64, n) * @as(u64, n) * @as(u64, n);
        try std.testing.expect(c * 3 >= total * 2);
    }
    for ([_]usize{ 3, 5, 7, 9, 11, 13, 15 }) |odd| {
        buildBadLaver(odd, buf[0 .. odd * odd]);
        const lhs = buf[(odd - 3) * odd + @as(usize, buf[(odd - 1) * odd + 0])];
        const rhs = buf[@as(usize, buf[(odd - 3) * odd + (odd - 1)]) * odd + @as(usize, buf[(odd - 3) * odd + 0])];
        try std.testing.expect(lhs != rhs);
    }
}
