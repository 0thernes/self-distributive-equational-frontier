// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
'use strict';

(function () {
  const DATA = window.SD_ATLAS_DATA;
  if (!DATA) return;

  // 1. Render 5-Track Blueprint Cards
  const trackList = document.getElementById('track-list');
  const tracks = [
    {
      title: 'Track 1: 410 x 410 Chiral Order-<=3 Finite-Shelf Atlas',
      theorem: 'Palomar.track1_complete_finite_atlas & track1_e48_not_implies_e374',
      axioms: '[propext, Quot.sound] (zero Classical.choice)',
      detail: 'Resolves 168,100 / 168,100 finite-shelf pairs (69,069 TRUE, 99,031 FALSE, 0 OPEN) via 104 finite classes, 243 Hasse covers, 855 atomic edge proofs, 10,816 named quotient theorems, and 36 irreducible finite shelves peaking at exact order-9 M_48,9.',
      open: false,
    },
    {
      title: 'Track 2: Classical & Bad Laver Tables S_n',
      theorem: 'Palomar.track2_bad_laver_frontier',
      axioms: '[propext, Classical.choice, Quot.sound]',
      detail: 'Kernel-verifies A_1..A_4, all-odd impossibility at (n-3, n-1, 0), period-complete divisibility homomorphism S_{m*q} ->> S_q, and universal 2-adic exact-LD tail transfer f(m * 2^k) >= 2/m (yielding f(3 * 2^k) >= 2/3).',
      open: false,
    },
    {
      title: 'Track 3: Quantum Yang-Baxter, Skew Left Braces & Q4',
      theorem: 'Palomar.track3_yang_baxter_and_minimal_non_medial',
      axioms: '[] (ZERO axioms!)',
      detail: 'Exact biconditionals IsShelf <-> QYBE, IsRack <-> bijective QYBE, IsQuandle <-> diagonal bijective QYBE, Guarnieri-Vendramin SkewLeftBrace.ybMap_isYangBaxter, and minimal order-4 non-medial involutory quandle nonMedialQ4.',
      open: false,
    },
    {
      title: 'Track 4: Finite-vs-Infinite Separation (Jezek-Dehornoy)',
      theorem: 'Palomar.track4_finite_infinite_separation',
      axioms: '[propext, Quot.sound] (zero Classical.choice)',
      detail: 'Constructive Pigeonhole proof that every finite E316/E367 shelf is 3-trivial (E320/E313), plus infinite Nat-shift and Int-dyadic countermodels. Honest boundary: infinite non-3-triviality for E316/E367 is cited from Dehornoy (1998); infinite LD+E371 -> E313 (4 pairs) remains OPEN_INFINITE_ONLY.',
      open: true,
    },
    {
      title: 'Track 5: Sovereign Bridge to Open Finite E677 -> E255',
      theorem: 'Palomar.track5_equation677_bridge',
      axioms: 'LD+E677->E255: [] ZERO axioms; finite reduction: standard core',
      detail: 'Proves every LD + E677 magma (finite or infinite) is idempotent and satisfies E255 (witnessed by R_5 and non-involutory F_11), plus unconditional finite left-bijectivity and right-fixed-point reduction. Honest boundary: unrestricted finite E677 -> E255 without LD remains OPEN.',
      open: true,
    },
  ];
  for (const t of tracks) {
    const div = document.createElement('div');
    div.className = 'track-card' + (t.open ? ' open-boundary' : '');
    const h3 = document.createElement('h3');
    h3.textContent = t.title;
    const p1 = document.createElement('p');
    p1.className = 'mono';
    p1.textContent = t.theorem + '  |  Axioms: ' + t.axioms;
    const p2 = document.createElement('p');
    p2.textContent = t.detail;
    div.append(h3, p1, p2);
    trackList.appendChild(div);
  }

  // 2. Populate 410-Equation Selectors
  const selSrc = document.getElementById('eq-src');
  const selDst = document.getElementById('eq-dst');
  const pairOut = document.getElementById('pair-result');

  DATA.equations.forEach((eq) => {
    const label = 'E' + eq.id + ': ' + eq.str + ' (C' + eq.cid + ')';
    const o1 = document.createElement('option');
    o1.value = String(eq.id);
    o1.textContent = label;
    const o2 = o1.cloneNode(true);
    selSrc.appendChild(o1);
    selDst.appendChild(o2);
  });

  // Compute 104x104 transitive closure from Hasse covers
  const K = DATA.n_classes;
  const reach = Array.from({ length: K }, (_, i) =>
    Array.from({ length: K }, (_, j) => i === j)
  );
  const adj = Array.from({ length: K }, () => []);
  for (const [u, v] of DATA.hasse_covers) {
    reach[u][v] = true;
    adj[u].push(v);
  }
  for (let k = 0; k < K; k++) {
    for (let i = 0; i < K; i++) {
      if (reach[i][k]) {
        for (let j = 0; j < K; j++) {
          if (reach[k][j]) reach[i][j] = true;
        }
      }
    }
  }

  function shortestPath(s, t) {
    const q = [[s]];
    const seen = new Set([s]);
    while (q.length > 0) {
      const path = q.shift();
      const cur = path[path.length - 1];
      if (cur === t) return path;
      for (const nxt of adj[cur]) {
        if (!seen.has(nxt)) {
          seen.add(nxt);
          q.push(path.concat([nxt]));
        }
      }
    }
    return null;
  }

  function satBit(model, eqId) {
    const mask = BigInt(model.sat_mask_hex);
    return ((mask >> BigInt(eqId)) & 1n) === 1n;
  }

  function renderPair() {
    const i = Number(selSrc.value);
    const j = Number(selDst.value);
    const ei = DATA.equations[i];
    const ej = DATA.equations[j];
    const ci = ei.cid;
    const cj = ej.cid;
    pairOut.textContent = '';

    const title = document.createElement('p');
    title.className = 'mono';
    title.textContent = 'Query: E' + i + ' [' + ei.str + ']  ==>  E' + j + ' [' + ej.str + ']';
    pairOut.appendChild(title);

    if (reach[ci][cj]) {
      const v = document.createElement('p');
      v.className = 'verdict-true';
      const finOnly = DATA.finite_only_pairs.some((p) => p[0] === i && p[1] === j);
      v.textContent = finOnly
        ? 'VERDICT: TRUE IN ALL FINITE SHELVES (Finite-vs-Infinite Separation via Jezek Theorem; NOT provable in general shelves!)'
        : 'VERDICT: TRUE IN ALL SHELVES (Kernel-proved in Lean 4.35.0: SelfDistributive.QuotientMatrix.q_' + ci + '_' + cj + ')';
      pairOut.appendChild(v);

      const path = shortestPath(ci, cj);
      const pInfo = document.createElement('p');
      pInfo.className = 'mono';
      pInfo.textContent = 'Quotient class chain (' + path.length + ' nodes): ' + path.map((c) => 'C' + c + '(E' + DATA.reps[c] + ')').join(' -> ');
      pairOut.appendChild(pInfo);
    } else {
      const v = document.createElement('p');
      v.className = 'verdict-false';
      v.textContent = 'VERDICT: FALSE (Refuted by finite shelf countermodel in SelfDistributive.QuotientMatrix.q_' + ci + '_' + cj + ')';
      pairOut.appendChild(v);

      const sep = DATA.models.find((m) => satBit(m, i) && !satBit(m, j));
      if (sep) {
        const mInfo = document.createElement('p');
        mInfo.className = 'mono';
        mInfo.textContent = 'Minimal separating shelf: M' + sep.id + ' (' + sep.name + ', order n = ' + sep.n + ')';
        pairOut.appendChild(mInfo);

        const tbl = document.createElement('table');
        tbl.className = 'cayley-table';
        const thead = document.createElement('thead');
        const hr = document.createElement('tr');
        const corner = document.createElement('th');
        corner.textContent = '▷';
        hr.appendChild(corner);
        for (let c = 0; c < sep.n; c++) {
          const th = document.createElement('th');
          th.textContent = String(c);
          hr.appendChild(th);
        }
        thead.appendChild(hr);
        tbl.appendChild(thead);
        const tbody = document.createElement('tbody');
        for (let r = 0; r < sep.n; r++) {
          const tr = document.createElement('tr');
          const th = document.createElement('th');
          th.textContent = String(r);
          tr.appendChild(th);
          for (let c = 0; c < sep.n; c++) {
            const td = document.createElement('td');
            td.textContent = String(sep.table[r][c]);
            tr.appendChild(td);
          }
          tbody.appendChild(tr);
        }
        tbl.appendChild(tbody);
        pairOut.appendChild(tbl);
      }
    }
  }

  document.getElementById('btn-check-pair').addEventListener('click', renderPair);
  document.getElementById('btn-preset-e48').addEventListener('click', () => {
    selSrc.value = '48';
    selDst.value = '374';
    renderPair();
  });
  document.getElementById('btn-preset-jezek').addEventListener('click', () => {
    selSrc.value = '316';
    selDst.value = '313';
    renderPair();
  });

  // Initial view: E48 -/-> E374 (the order-9 headline discovery!)
  selSrc.value = '48';
  selDst.value = '374';
  renderPair();

  // 3. Render Bad Laver Spectrum Table
  const laverSel = document.getElementById('laver-filter');
  const laverWrap = document.getElementById('laver-table-wrap');
  function isPow2(n) { return n > 0 && (n & (n - 1)) === 0; }
  function renderLaver() {
    const mode = laverSel.value;
    const rows = DATA.bad_laver.filter((r) => {
      if (mode === 'pow2') return isPow2(r.n);
      if (mode === 'band3') return r.n % 3 === 0 && isPow2(r.n / 3);
      if (mode === 'odd') return r.n >= 3 && r.n % 2 === 1;
      return true;
    });
    laverWrap.textContent = '';
    const tbl = document.createElement('table');
    const thead = document.createElement('thead');
    const hr = document.createElement('tr');
    ['Order n', 'LD Triples', 'Total n^3', 'LD Ratio f(n)', '2-Adic Class'].forEach((h) => {
      const th = document.createElement('th');
      th.textContent = h;
      hr.appendChild(th);
    });
    thead.appendChild(hr);
    tbl.appendChild(thead);
    const tbody = document.createElement('tbody');
    for (const r of rows) {
      const tr = document.createElement('tr');
      let cls = 'General even';
      if (isPow2(r.n)) cls = 'Classical Laver 2^k (exact LD = 1)';
      else if (r.n % 2 === 1) cls = 'Odd (all-odd theorem: < 1)';
      else if (r.n % 3 === 0 && isPow2(r.n / 3)) cls = '3 * 2^k band (theorem: >= 2/3)';
      [String(r.n), String(r.ld_triples), String(r.total_triples), r.ratio.toFixed(6), cls].forEach((txt) => {
        const td = document.createElement('td');
        td.textContent = txt;
        tr.appendChild(td);
      });
      tbody.appendChild(tr);
    }
    tbl.appendChild(tbody);
    laverWrap.appendChild(tbl);
  }
  laverSel.addEventListener('change', renderLaver);
  laverSel.value = 'band3';
  renderLaver();

  // 4. Render Multi-Kernel Audit Table
  const kWrap = document.getElementById('kernel-table-wrap');
  const kTbl = document.createElement('table');
  const kHead = document.createElement('thead');
  const kHr = document.createElement('tr');
  ['Verifier / Kernel', 'Role', 'Status', 'Key Metric'].forEach((h) => {
    const th = document.createElement('th');
    th.textContent = h;
    kHr.appendChild(th);
  });
  kHead.appendChild(kHr);
  kTbl.appendChild(kHead);
  const kBody = document.createElement('tbody');
  for (const row of DATA.kernel_audit) {
    const tr = document.createElement('tr');
    row.forEach((txt) => {
      const td = document.createElement('td');
      td.textContent = txt;
      tr.appendChild(td);
    });
    kBody.appendChild(tr);
  }
  kTbl.appendChild(kBody);
  kWrap.appendChild(kTbl);
})();
