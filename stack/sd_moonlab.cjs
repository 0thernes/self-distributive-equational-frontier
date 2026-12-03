// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
//
// Stage 1 of the Classical Quantum-Information Demonstration:
// 6-Qubit (4 x 4 x 4 = 64-dim) Moonlab Classical State-Vector Simulation of the
// Set-Theoretic Quantum Yang-Baxter Braid Operator R|x,y> = |x |> y, x>
// induced by our Lean-verified minimal non-medial involutory quandle `nonMedialQ4`.
//
// HONEST LABELLING:
//   * Moonlab (tsotchke/moonlab v1.2.1, vendored prebuilt WASM, MIT) runs as a
//     CLASSICAL STATE-VECTOR SIMULATOR on the CPU under Node.js.
//     No quantum hardware is used, and this simulation is strictly OUTSIDE the
//     Lean 4.35.0 formal proof trust base.
//   * Pseudo-random test states use deterministic 64-bit integer mixers from
//     tsotchke/quantum_rng (NOT quantum randomness).
//
// Run:  node stack/sd_moonlab.cjs
'use strict';
const path = require('node:path');
const fs = require('node:fs');

const ROOT = path.join(__dirname, '..');
const MOONLAB_JS = path.join(ROOT, 'third_party', 'moonlab', 'moonlab.js');
const OUT_JSON = path.join(ROOT, 'results', 'moonlab_qybe_report.json');
const TOL = 1e-12;
const N_STATES = 500;

// Deterministic integer mixer stream (JS BigInt twin of stack/sd_qrng.c, MIT Tsotchke)
const MASK = (1n << 64n) - 1n;
const QRNG_FINE_STRUCTURE = 0x7297352743776A1Bn;
const QRNG_PLANCK = 0x6955927086495225n;
const QRNG_GOLDEN_RATIO = 0x9E3779B97F4A7C15n;
const QRNG_SQRT2 = 0x6A09E667F3BCC908n;
const QRNG_HEISENBERG = 0xC13FA9A902A6328Fn;
const QRNG_SCHRODINGER = 0x91E10DA5C79E7B1Dn;
const QRNG_PAULI_X = 0x4C957F2D8A1E6B3Cn;
const QRNG_PAULI_Y = 0xD3E99E3B6C1A4F78n;
const QRNG_PAULI_Z = 0x8F142FC07892A5B6n;

function splitmix64(x) {
  x ^= x >> 30n;
  x = (x * 0xbf58476d1ce4e5b9n) & MASK;
  x ^= x >> 27n;
  x = (x * 0x94d049bb133111ebn) & MASK;
  x ^= x >> 31n;
  x = (x * QRNG_HEISENBERG) & MASK;
  x ^= x >> 29n;
  return x;
}
function hadamardMix(x) {
  x = splitmix64(x);
  x ^= (QRNG_PAULI_X * (x >> 12n)) & MASK;
  x = (x * QRNG_FINE_STRUCTURE) & MASK;
  x ^= (QRNG_PAULI_Y * (x >> 25n)) & MASK;
  x = (x * QRNG_PLANCK) & MASK;
  x ^= (QRNG_PAULI_Z * (x >> 27n)) & MASK;
  x = (x * QRNG_SCHRODINGER) & MASK;
  x ^= x >> 13n;
  return x;
}
function absorbSeed(bytes) {
  const len = BigInt(bytes.length);
  let h = QRNG_SQRT2 ^ splitmix64((len + QRNG_GOLDEN_RATIO) & MASK);
  for (const b of bytes) {
    h ^= (BigInt(b) + QRNG_GOLDEN_RATIO + ((h << 6n) & MASK) + (h >> 2n)) & MASK;
    h = hadamardMix(h);
  }
  return h ^ splitmix64(len);
}
function le64(seed) {
  const out = [];
  let s = BigInt(seed) & MASK;
  for (let i = 0; i < 8; i++) { out.push(Number(s & 0xFFn)); s >>= 8n; }
  return out;
}
class CounterStream {
  constructor(seed) { this.S = absorbSeed(le64(seed)); this.i = 0n; }
  next() {
    this.i += 1n;
    return hadamardMix((this.S + this.i * QRNG_GOLDEN_RATIO) & MASK);
  }
  unit() { return Number(this.next() >> 11n) / 9007199254740992; }
  signed() { return 2 * this.unit() - 1; }
}
const hex16 = (x) => x.toString(16).padStart(16, '0');

// Lean-verified order-4 minimal non-medial involutory quandle `nonMedialQ4`
const NON_MEDIAL_Q4 = [
  [0, 1, 3, 2],
  [0, 1, 2, 3],
  [3, 1, 2, 0],
  [2, 1, 0, 3],
];

// Tampered negative control (flips (0,2) from 3 to 2, breaking LD)
const TAMPERED_NON_LD = [
  [0, 1, 2, 2],
  [0, 1, 2, 3],
  [3, 1, 2, 0],
  [2, 1, 0, 3],
];

function applyR12(tbl, ampsIn) {
  const out = Array.from({ length: 64 }, () => [0.0, 0.0]);
  for (let x = 0; x < 4; x++) {
    for (let y = 0; y < 4; y++) {
      const nx = tbl[x][y], ny = x;
      for (let z = 0; z < 4; z++) {
        const src = (x << 4) | (y << 2) | z;
        const dst = (nx << 4) | (ny << 2) | z;
        out[dst][0] += ampsIn[src][0];
        out[dst][1] += ampsIn[src][1];
      }
    }
  }
  return out;
}

function applyR23(tbl, ampsIn) {
  const out = Array.from({ length: 64 }, () => [0.0, 0.0]);
  for (let x = 0; x < 4; x++) {
    for (let y = 0; y < 4; y++) {
      for (let z = 0; z < 4; z++) {
        const ny = tbl[y][z], nz = y;
        const src = (x << 4) | (y << 2) | z;
        const dst = (x << 4) | (ny << 2) | nz;
        out[dst][0] += ampsIn[src][0];
        out[dst][1] += ampsIn[src][1];
      }
    }
  }
  return out;
}

(async () => {
  let failures = 0;
  const check = (name, ok, detail) => {
    if (!ok) failures++;
    console.log(`[moonlab] ${ok ? 'PASS' : 'FAIL'}  ${name}${detail ? ' (' + detail + ')' : ''}`);
    return ok;
  };

  console.log('[moonlab] Classical 6-qubit Moonlab WASM Yang-Baxter braiding simulation (NO quantum hardware; outside Lean trust base).');

  // Record first 5 mixer words for cross-verification against C11 stack/sd_qrng.c
  const katStream = new CounterStream(2026);
  const first5 = Array.from({ length: 5 }, () => hex16(katStream.next()));

  const factory = require(MOONLAB_JS);
  const M = await factory({});
  const STATE_BYTES = 256;

  function newState6() {
    const p = M._malloc(STATE_BYTES);
    M.HEAPU8.fill(0, p, p + STATE_BYTES);
    const rc = M._quantum_state_init(p, 6);
    if (rc !== 0) throw new Error('quantum_state_init(6) rc=' + rc);
    return p;
  }
  const dimOf = (p) => M.HEAPU32[(p + 4) >> 2];
  const ampPtr = (p) => M.HEAPU32[(p + 8) >> 2];

  function writeAmps64(p, amps) {
    const a = ampPtr(p) >> 3;
    for (let k = 0; k < 64; k++) {
      M.HEAPF64[a + 2 * k] = amps[k][0];
      M.HEAPF64[a + 2 * k + 1] = amps[k][1];
    }
  }
  function readAmps64(p) {
    const a = ampPtr(p) >> 3;
    const out = new Array(64);
    for (let k = 0; k < 64; k++) {
      out[k] = [M.HEAPF64[a + 2 * k], M.HEAPF64[a + 2 * k + 1]];
    }
    return out;
  }
  function l2Dist(pa, pb) {
    const a = ampPtr(pa) >> 3, b = ampPtr(pb) >> 3;
    let s = 0.0;
    for (let k = 0; k < 64; k++) {
      const dr = M.HEAPF64[a + 2 * k] - M.HEAPF64[b + 2 * k];
      const di = M.HEAPF64[a + 2 * k + 1] - M.HEAPF64[b + 2 * k + 1];
      s += dr * dr + di * di;
    }
    return Math.sqrt(s);
  }
  function normOf(p) {
    const a = ampPtr(p) >> 3;
    let s = 0.0;
    for (let k = 0; k < 64; k++) {
      const r = M.HEAPF64[a + 2 * k], im = M.HEAPF64[a + 2 * k + 1];
      s += r * r + im * im;
    }
    return Math.sqrt(s);
  }

  const pIn = newState6();
  const pLhs = newState6();
  const pRhs = newState6();
  check('Moonlab 6-qubit state dimension is 64', dimOf(pIn) === 64);

  // 1. Test exact QYBE braid equality R12 R23 R12 |psi> = R23 R12 R23 |psi> across 500 states
  const rng = new CounterStream(2026);
  let maxQybeErr = 0.0;
  let maxUnitErr = 0.0;
  let maxTamperErr = 0.0;

  for (let s = 0; s < N_STATES; s++) {
    const raw = Array.from({ length: 64 }, () => [rng.signed(), rng.signed()]);
    writeAmps64(pIn, raw);
    M._quantum_state_normalize(pIn);
    const psi = readAmps64(pIn);

    const lhs = applyR12(NON_MEDIAL_Q4, applyR23(NON_MEDIAL_Q4, applyR12(NON_MEDIAL_Q4, psi)));
    const rhs = applyR23(NON_MEDIAL_Q4, applyR12(NON_MEDIAL_Q4, applyR23(NON_MEDIAL_Q4, psi)));
    writeAmps64(pLhs, lhs);
    writeAmps64(pRhs, rhs);

    maxQybeErr = Math.max(maxQybeErr, l2Dist(pLhs, pRhs));
    maxUnitErr = Math.max(maxUnitErr, Math.abs(normOf(pLhs) - 1.0), Math.abs(normOf(pRhs) - 1.0));

    if (s < 20) {
      const tlhs = applyR12(TAMPERED_NON_LD, applyR23(TAMPERED_NON_LD, applyR12(TAMPERED_NON_LD, psi)));
      const trhs = applyR23(TAMPERED_NON_LD, applyR12(TAMPERED_NON_LD, applyR23(TAMPERED_NON_LD, psi)));
      writeAmps64(pLhs, tlhs);
      writeAmps64(pRhs, trhs);
      maxTamperErr = Math.max(maxTamperErr, l2Dist(pLhs, pRhs));
    }
  }

  check(`QYBE braid identity ||R12 R23 R12 |psi> - R23 R12 R23 |psi>||_2 < 1e-12 (${N_STATES} states)`,
    maxQybeErr < TOL, `max err = ${maxQybeErr.toExponential(2)}`);
  check('Unitarity preservation ||B|psi>||_2 = 1', maxUnitErr < TOL, `max err = ${maxUnitErr.toExponential(2)}`);
  check('Negative tamper control breaks QYBE strictly (> 0.1)', maxTamperErr > 0.1, `max err = ${maxTamperErr.toFixed(4)}`);

  // 2. Verify entanglement generation on separable 2-qudit input |+> (x) |0,2-superposition>
  // Input |psi_sep> = (1/2)(|0>+|1>) (x) (1/sqrt(2))(|0>+|2>) (x) |0>:
  // Under R12: |0,0>->|0,0>, |0,2>->|3,0>, |1,0>->|0,1>, |1,2>->|2,1>
  // Reduced density matrix rho_A on qudit 1 has Tr(rho_A^2) < 1 (genuinely entangled!).
  const sep = Array.from({ length: 64 }, () => [0.0, 0.0]);
  for (const x of [0, 1]) {
    for (const y of [0, 2]) {
      sep[(x << 4) | (y << 2) | 0] = [0.5, 0.0];
    }
  }
  const braided = applyR12(NON_MEDIAL_Q4, sep);
  // Compute purity Tr(rho_A^2) of first 2-qubit register (4x4 reduced density matrix)
  let purity = 0.0;
  for (let a = 0; a < 4; a++) {
    for (let b = 0; b < 4; b++) {
      let re = 0.0, im = 0.0;
      for (let rest = 0; rest < 16; rest++) {
        const va = braided[(a << 4) | rest];
        const vb = braided[(b << 4) | rest];
        re += va[0] * vb[0] + va[1] * vb[1];
        im += va[1] * vb[0] - va[0] * vb[1];
      }
      purity += re * re + im * im;
    }
  }
  check('Braiding R(nonMedialQ4) generates genuine bipartite entanglement (Tr(rho_A^2) = 5/8 < 1)',
    purity < 0.99 && Math.abs(purity - 0.625) < TOL, `purity = ${purity.toFixed(6)}`);

  const report = {
    engine: 'moonlab-wasm-v1.2.1',
    honest_label: 'Classical 6-qubit CPU state-vector simulation (NO quantum hardware; outside Lean trust base)',
    quandle: 'nonMedialQ4 (order 4 involutory quandle)',
    qubits: 6,
    dimension: 64,
    states_tested: N_STATES,
    max_qybe_l2_err: maxQybeErr,
    max_unitarity_err: maxUnitErr,
    tampered_control_max_l2_err: maxTamperErr,
    braided_separable_purity: purity,
    mixer_seed: 2026,
    mixer_first5: first5,
    all_passed: failures === 0,
  };
  fs.mkdirSync(path.dirname(OUT_JSON), { recursive: true });
  fs.writeFileSync(OUT_JSON, JSON.stringify(report, null, 2) + '\n', 'utf8');
  console.log(`[moonlab] Wrote ${OUT_JSON} (all_passed=${failures === 0})`);
  process.exit(failures === 0 ? 0 : 1);
})();
