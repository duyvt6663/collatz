#!/usr/bin/env node
'use strict';

/*
 * Exhaustive shortcut-orbit enumerator for 3n+1 and 3n-1.
 *
 * Shortcut maps (one step per state):
 *   plus : x -> x/2 if x even, (3x+1)/2 if x odd
 *   minus: x -> x/2 if x even, (3x-1)/2 if x odd
 *
 * All orbit arithmetic uses JavaScript BigInt, so every intermediate value is
 * exact regardless of size.  For every positive start n < LIMIT we record:
 *   - the basin reached (plus: 1; minus: 1, 5 or 17),
 *   - the exact orbit minimum m,
 *   - the first step t at which m is reached (the start itself is step 0),
 *   - the parity word of the 16 states immediately before that first minimum,
 *     when t >= 16.  Bit 0 of the word is the parity of the state immediately
 *     before the minimum; bit 15 is the oldest of the 16 states.
 *
 * Usage: node enumerate.js [LIMIT] [OUTDIR]
 */

const fs = require('fs');
const path = require('path');

const LIMIT = Number(process.argv[2] || 10000000);
const OUTDIR = process.argv[3] || 'out';
if (!Number.isSafeInteger(LIMIT) || LIMIT < 2) {
  throw new Error('LIMIT must be a safe integer >= 2');
}
fs.mkdirSync(OUTDIR, { recursive: true });

const SAMPLE_MAX_N = 5000;
const SAMPLE_STRIDE = 4999;

const MAP_NAMES = ['plus', 'minus'];
const BASIN_NAMES = {
  plus: ['1'],
  minus: ['1', '5', '17'],
};
// Index into per-(map,basin) arrays.
const PB_PLUS_1 = 0;
const PB_MINUS_1 = 1;
const PB_MINUS_5 = 2;
const PB_MINUS_17 = 3;
const PARITY_GROUPS = [
  { map: 'plus', basin: '1', index: PB_PLUS_1 },
  { map: 'minus', basin: '1', index: PB_MINUS_1 },
  { map: 'minus', basin: '5', index: PB_MINUS_5 },
  { map: 'minus', basin: '17', index: PB_MINUS_17 },
];

const WORD_MOD = 65536;
const parityCounts = Array.from({ length: 4 }, () => new Uint32Array(WORD_MOD));
const noWordCounts = new Uint32Array(4);

// Exact minimum counts, keyed by Number (all minima are <= the start < LIMIT,
// hence safely representable as a Number).  Key: map + '|' + basin + '|' + m.
const minCounts = new Map();
// For each exact minimum, a sparse array holding first-hit-step counts.
// Key: map + '|' + basin + '|' + m.
const minStepCounts = new Map();
// Basin totals are double-checked against these counters.
const basinTotals = new Map();
const samples = [];

function bump(map, basin, m, t) {
  const key = map + '|' + basin + '|' + m;
  minCounts.set(key, (minCounts.get(key) || 0) + 1);
  let steps = minStepCounts.get(key);
  if (!steps) {
    steps = new Map();
    minStepCounts.set(key, steps);
  }
  steps.set(t, (steps.get(t) || 0) + 1);
}

function bumpBasin(map, basin) {
  const key = map + '|' + basin;
  basinTotals.set(key, (basinTotals.get(key) || 0) + 1);
}

function wordString(mask, length) {
  // Bit i is the parity of the state i steps before the minimum; bit 0 is
  // the latest state.  Print oldest -> newest.
  let s = '';
  for (let i = length - 1; i >= 0; i--) s += ((mask >>> i) & 1) ? '1' : '0';
  return s;
}

function hex16(mask) {
  return mask.toString(16).padStart(4, '0');
}

const startedAt = new Date().toISOString();
const t0 = process.hrtime.bigint();
let maxPlusStep = 0;
let maxMinusStep = 0;

for (let n = 1; n < LIMIT; n++) {
  const start = BigInt(n);

  // ---------------- plus map: x -> x/2 or (3x+1)/2 ----------------
  {
    let x = start;
    let step = 0;
    let min = x;
    let firstStep = 0;
    let mask = 0;
    let appended = 0;
    let wordAtMin = 0;

    while (x !== 1n) {
      if ((x & 1n) === 1n) {
        mask = ((mask << 1) | 1) & 0xffff;
        appended++;
        x = (3n * x + 1n) / 2n;
      } else {
        mask = (mask << 1) & 0xffff;
        appended++;
        x = x / 2n;
      }
      step++;
      if (x < min) {
        min = x;
        firstStep = step;
        wordAtMin = mask;
      }
      if (step > 10000000) throw new Error(`plus orbit guard exceeded at n=${n}`);
    }
    if (min !== 1n) throw new Error(`plus min != 1 at n=${n}: ${min}`);
    const m = Number(min);
    bump('plus', '1', m, firstStep);
    bumpBasin('plus', '1');
    if (firstStep >= 16) {
      parityCounts[PB_PLUS_1][wordAtMin]++;
    } else {
      noWordCounts[PB_PLUS_1]++;
    }
    if (firstStep > maxPlusStep) maxPlusStep = firstStep;
    if (n <= SAMPLE_MAX_N || n % SAMPLE_STRIDE === 0) {
      samples.push({
        n,
        map: 'plus',
        basin: '1',
        min: m,
        first_step: firstStep,
        word16: firstStep >= 16 ? wordString(wordAtMin, 16) : '',
      });
    }
  }

  // ---------------- minus map: x -> x/2 or (3x-1)/2 ----------------
  {
    let x = start;
    let step = 0;
    let min = x;
    let firstStep = 0;
    let mask = 0;
    let appended = 0;
    let wordAtMin = 0;
    let basin = '';

    while (true) {
      if (x === 1n) { basin = '1'; break; }
      if (x === 5n) { basin = '5'; break; }
      if (x === 17n) { basin = '17'; break; }

      if ((x & 1n) === 1n) {
        mask = ((mask << 1) | 1) & 0xffff;
        appended++;
        x = (3n * x - 1n) / 2n;
      } else {
        mask = (mask << 1) & 0xffff;
        appended++;
        x = x / 2n;
      }
      step++;
      if (x < min) {
        min = x;
        firstStep = step;
        wordAtMin = mask;
      }
      if (step > 10000000) throw new Error(`minus orbit guard exceeded at n=${n}`);
    }
    if (min !== BigInt(basin)) {
      throw new Error(`minus min ${min} != basin ${basin} at n=${n}`);
    }
    const m = Number(min);
    bump('minus', basin, m, firstStep);
    bumpBasin('minus', basin);
    let group;
    if (basin === '1') group = PB_MINUS_1;
    else if (basin === '5') group = PB_MINUS_5;
    else group = PB_MINUS_17;
    if (firstStep >= 16) {
      parityCounts[group][wordAtMin]++;
    } else {
      noWordCounts[group]++;
    }
    if (firstStep > maxMinusStep) maxMinusStep = firstStep;
    if (n <= SAMPLE_MAX_N || n % SAMPLE_STRIDE === 0) {
      samples.push({
        n,
        map: 'minus',
        basin,
        min: m,
        first_step: firstStep,
        word16: firstStep >= 16 ? wordString(wordAtMin, 16) : '',
      });
    }
  }
}

const elapsedSeconds = Number(process.hrtime.bigint() - t0) / 1e9;
const finishedAt = new Date().toISOString();

const summary = {
  started_at: startedAt,
  finished_at: finishedAt,
  elapsed_seconds: elapsedSeconds,
  limit_exclusive: LIMIT,
  starts_n: LIMIT - 1,
  range: `1 <= n < ${LIMIT}`,
  arithmetic: 'JavaScript BigInt (exact, unbounded)',
  shortcut_maps: {
    plus: 'x/2 if even, (3x+1)/2 if odd',
    minus: 'x/2 if even, (3x-1)/2 if odd',
  },
  minimum_definition: 'orbit minimum including the start at step 0; first minimum reported',
  parity_word_definition:
    '16 bits, oldest to newest, of the 16 states immediately before the first minimum; requires first_step >= 16; in CSV files bit 0 is the latest pre-minimum state',
  sample_selection: `n <= ${SAMPLE_MAX_N} or n % ${SAMPLE_STRIDE} === 0; used only for independent spot checks`,
  basin_totals: Object.fromEntries([...basinTotals.entries()].sort()),
  min_counts: Object.fromEntries([...minCounts.entries()].sort()),
  max_observed_first_step: { plus: maxPlusStep, minus: maxMinusStep },
};

fs.writeFileSync(path.join(OUTDIR, 'run_info.json'), JSON.stringify(summary, null, 2) + '\n');

// min_counts.csv
{
  const rows = ['map,basin,min,count'];
  for (const [key, count] of [...minCounts.entries()].sort()) {
    const [map, basin, m] = key.split('|');
    rows.push(`${map},${basin},${m},${count}`);
  }
  fs.writeFileSync(path.join(OUTDIR, 'min_counts.csv'), rows.join('\n') + '\n');
}

// min_step_counts.csv
{
  const rows = ['map,basin,min,first_step,count'];
  for (const [key, steps] of [...minStepCounts.entries()].sort()) {
    const [map, basin, m] = key.split('|');
    for (const [t, count] of [...steps.entries()].sort((a, b) => a[0] - b[0])) {
      rows.push(`${map},${basin},${m},${t},${count}`);
    }
  }
  fs.writeFileSync(path.join(OUTDIR, 'min_step_counts.csv'), rows.join('\n') + '\n');
}

// parity16_counts.csv (only nonzero words)
{
  const rows = ['map,basin,word_hex,word_oldest_to_newest,count'];
  for (const g of PARITY_GROUPS) {
    const counts = parityCounts[g.index];
    for (let w = 0; w < WORD_MOD; w++) {
      if (counts[w] !== 0) {
        rows.push(`${g.map},${g.basin},${hex16(w)},${wordString(w, 16)},${counts[w]}`);
      }
    }
  }
  fs.writeFileSync(path.join(OUTDIR, 'parity16_counts.csv'), rows.join('\n') + '\n');
}

// parity16_support_summary.csv
{
  const rows = ['map,basin,starts_with_first_step_lt_16,starts_with_16bit_word,distinct_16bit_words'];
  for (const g of PARITY_GROUPS) {
    let distinct = 0;
    const counts = parityCounts[g.index];
    for (let w = 0; w < WORD_MOD; w++) if (counts[w] !== 0) distinct++;
    rows.push(`${g.map},${g.basin},${noWordCounts[g.index]},${basinTotals.get(g.map + '|' + g.basin) - noWordCounts[g.index]},${distinct}`);
  }
  fs.writeFileSync(path.join(OUTDIR, 'parity16_support_summary.csv'), rows.join('\n') + '\n');
}

// Small exact sample for an independent Python checker.
{
  const rows = ['n,map,basin,min,first_step,word16'];
  for (const s of samples) {
    rows.push(`${s.n},${s.map},${s.basin},${s.min},${s.first_step},${s.word16}`);
  }
  fs.writeFileSync(path.join(OUTDIR, 'small_orbit_samples.csv'), rows.join('\n') + '\n');
}

// Internal conservation checks.  These are written to the log, not silently
// trusted.
{
  const lines = [];
  lines.push(`started_at=${startedAt}`);
  lines.push(`finished_at=${finishedAt}`);
  lines.push(`elapsed_seconds=${elapsedSeconds}`);
  lines.push(`range=1<=n<${LIMIT}`);
  lines.push(`starts_n=${LIMIT - 1}`);
  lines.push('arithmetic=BigInt');
  let minTotal = 0;
  for (const c of minCounts.values()) minTotal += c;
  lines.push(`sum_min_counts=${minTotal}`);
  let basinTotal = 0;
  for (const c of basinTotals.values()) basinTotal += c;
  lines.push(`sum_basin_totals=${basinTotal}`);
  let parityTotal = 0;
  for (let i = 0; i < 4; i++) {
    let s = 0;
    for (let w = 0; w < WORD_MOD; w++) s += parityCounts[i][w];
    parityTotal += s;
    lines.push(`parity_group_${i}_word_total=${s}`);
    lines.push(`parity_group_${i}_no_word=${noWordCounts[i]}`);
    lines.push(`parity_group_${i}_grand_total=${s + noWordCounts[i]}`);
  }
  lines.push(`parity_word_total=${parityTotal}`);
  lines.push(`max_observed_first_step_plus=${maxPlusStep}`);
  lines.push(`max_observed_first_step_minus=${maxMinusStep}`);
  lines.push('check_min_counts_equals_two_maps=' + (minTotal === 2 * (LIMIT - 1)));
  lines.push('check_parity_groups_cover_both_maps=' + ((() => {
    let s = 0; for (let i = 0; i < 4; i++) s += noWordCounts[i]; for (let w = 0; w < WORD_MOD; w++) for (let i = 0; i < 4; i++) s += parityCounts[i][w]; return s === 2 * (LIMIT - 1);
  })()));
  fs.writeFileSync(path.join(OUTDIR, 'run_log.txt'), lines.join('\n') + '\n');
}

console.log(JSON.stringify({
  elapsed_seconds: elapsedSeconds,
  starts_n: LIMIT - 1,
  max_observed_first_step: { plus: maxPlusStep, minus: maxMinusStep },
  output_dir: OUTDIR,
}, null, 2));
