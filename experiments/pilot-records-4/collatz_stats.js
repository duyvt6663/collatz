// Exact statistics of ordinary Collatz total stopping times for all n in [2, N].
// Run: node collatz_stats.js 100000000
//
// Definition: total stopping time = ordinary steps (n -> n/2 if even,
// n -> 3n+1 if odd) until first reaching 1.  steps(1)=0, hence 27 -> 111.
// tau[n] is stored in a Uint16Array for n <= N.  Odd n is advanced until the
// orbit first drops below n; that smaller value is already known.  JavaScript
// Numbers are exact integers up to 2^53-1; a BigInt fallback handles any
// pre-descent value above that safe range.
'use strict';

const fs = require('fs');
const path = require('path');
const N = Number(process.argv[2]);
if (!Number.isSafeInteger(N) || N < 2) {
  console.error('usage: node collatz_stats.js N   (N >= 2)');
  process.exit(2);
}

// Kahan-compensated accumulator kept as two doubles.
class Sum {
  constructor() { this.s = 0; this.c = 0; }
  add(x) {
    const y = x - this.c;
    const t = this.s + y;
    this.c = (t - this.s) - y;
    this.s = t;
  }
  value() { return this.s; }
}

function newAcc() {
  return {
    count: 0, within: 0,
    sumSteps: new Sum(), sumRatio: new Sum(), sumRatio2: new Sum(),
    sumZ: new Sum(), sumZ2: new Sum(),
    oddCount: 0, oddWithin: 0,
    oddSumSteps: new Sum(), oddSumRatio: new Sum(), oddSumRatio2: new Sum(),
    oddSumZ: new Sum(), oddSumZ2: new Sum(),
    maxSteps: 0, argmax: 0,
  };
}
function addAcc(a, n, steps) {
  const L = Math.log(n);
  const ratio = steps / L;
  const z = (steps - 10.428 * L) / Math.sqrt(L);
  const within = (steps <= Math.floor(10.46 * L)) ? 1 : 0;
  a.count++;
  a.within += within;
  a.sumSteps.add(steps);
  a.sumRatio.add(ratio);
  a.sumRatio2.add(ratio * ratio);
  a.sumZ.add(z);
  a.sumZ2.add(z * z);
  if (n & 1) {
    a.oddCount++;
    a.oddWithin += within;
    a.oddSumSteps.add(steps);
    a.oddSumRatio.add(ratio);
    a.oddSumRatio2.add(ratio * ratio);
    a.oddSumZ.add(z);
    a.oddSumZ2.add(z * z);
  }
  if (steps > a.maxSteps) { a.maxSteps = steps; a.argmax = n; }
}
function combineAcc(dst, src) {
  dst.count += src.count; dst.within += src.within;
  dst.sumSteps.add(src.sumSteps.value());
  dst.sumRatio.add(src.sumRatio.value());
  dst.sumRatio2.add(src.sumRatio2.value());
  dst.sumZ.add(src.sumZ.value());
  dst.sumZ2.add(src.sumZ2.value());
  dst.oddCount += src.oddCount; dst.oddWithin += src.oddWithin;
  dst.oddSumSteps.add(src.oddSumSteps.value());
  dst.oddSumRatio.add(src.oddSumRatio.value());
  dst.oddSumRatio2.add(src.oddSumRatio2.value());
  dst.oddSumZ.add(src.oddSumZ.value());
  dst.oddSumZ2.add(src.oddSumZ2.value());
  if (src.maxSteps > dst.maxSteps) { dst.maxSteps = src.maxSteps; dst.argmax = src.argmax; }
}
function mean(s, n) { return s / n; }
function popsd(s, s2, n) {
  const m = s / n;
  let v = s2 / n - m * m;
  if (v < 0 && v > -1e-12) v = 0;
  return Math.sqrt(v);
}
function csvHeader() {
  return 'decade,lo,hi,count,mean_steps_over_ln,sd_steps_over_ln,mean_z,sd_z,within_1046ln,share_1046ln,' +
         'odd_count,odd_mean_steps_over_ln,odd_sd_steps_over_ln,odd_mean_z,odd_sd_z,odd_within_1046ln,odd_share_1046ln,max_steps,argmax_n\n';
}
function csvRow(label, lo, hi, a) {
  const mr = mean(a.sumRatio.value(), a.count);
  const sr = popsd(a.sumRatio.value(), a.sumRatio2.value(), a.count);
  const mz = mean(a.sumZ.value(), a.count);
  const sz = popsd(a.sumZ.value(), a.sumZ2.value(), a.count);
  const omr = a.oddCount ? mean(a.oddSumRatio.value(), a.oddCount) : NaN;
  const osr = a.oddCount ? popsd(a.oddSumRatio.value(), a.oddSumRatio2.value(), a.oddCount) : NaN;
  const omz = a.oddCount ? mean(a.oddSumZ.value(), a.oddCount) : NaN;
  const osz = a.oddCount ? popsd(a.oddSumZ.value(), a.oddSumZ2.value(), a.oddCount) : NaN;
  return [label, lo, hi, a.count,
    mr.toFixed(15), sr.toFixed(15), mz.toFixed(15), sz.toFixed(15),
    a.within, (a.within / a.count).toFixed(15),
    a.oddCount, omr.toFixed(15), osr.toFixed(15), omz.toFixed(15), osz.toFixed(15),
    a.oddWithin, a.oddCount ? (a.oddWithin / a.oddCount).toFixed(15) : 'NaN',
    a.maxSteps, a.argmax].join(',') + '\n';
}

const t0 = process.hrtime.bigint();
const tau = new Uint16Array(N + 1);
tau[1] = 0;
const SAFE = Number.MAX_SAFE_INTEGER;

function oddStepsWithBigFallback(n) {
  let x = n, steps = 0;
  while (x >= n) {
    if (x & 1) {
      x = 3 * x + 1;
      if (x > SAFE) return oddStepsBig(n);
      steps++;
    } else {
      x = x / 2;
      steps++;
    }
    if (steps > 1000000) throw new Error('runaway pre-descent at n=' + n);
  }
  return steps + tau[x];
}
function oddStepsBig(n0) {
  const n = BigInt(n0);
  let x = n, steps = 0;
  while (x >= n) {
    if (x & 1n) { x = 3n * x + 1n; steps++; }
    else { x /= 2n; steps++; }
  }
  if (x > BigInt(N)) throw new Error('big fallback ended above N at n=' + n0);
  return steps + tau[Number(x)];
}

let maxPre = 0, argmaxPre = 0, bigFallbacks = 0;
for (let n = 2; n <= N; n++) {
  let s;
  if ((n & 1) === 0) {
    s = 1 + tau[n >> 1];
  } else {
    // inline common path for speed; track largest pre-descent value
    let x = n, steps = 0;
    while (x >= n) {
      if (x & 1) {
        x = 3 * x + 1;
        if (x > SAFE) { s = oddStepsBig(n); bigFallbacks++; break; }
        steps++;
      } else { x = x / 2; steps++; }
      if (steps > 1000000) throw new Error('runaway pre-descent at n=' + n);
    }
    if (s === undefined) s = steps + tau[x];
    if (x > maxPre) { maxPre = x; argmaxPre = n; }
  }
  if (s >= 65535) throw new Error('tau overflow at n=' + n + ': ' + s);
  tau[n] = s;
}
const t1 = process.hrtime.bigint();
console.error(`built tau[2..${N}]; big_fallbacks=${bigFallbacks} max_pre_descent_value=${maxPre} at n=${argmaxPre}`);
if (N >= 8400511 && (tau[27] !== 111 || tau[8400511] !== 685)) {
  console.error(`validation FAIL: tau[27]=${tau[27]} tau[8400511]=${tau[8400511]}`);
  process.exit(5);
}

// Optional deterministic sample dump for an independent BigInt spot-check.
const sampleOut = process.env.TAU_SAMPLE_OUT;
if (sampleOut) {
  let seed = 0x9e3779b9 >>> 0;
  const rnd = () => {
    seed ^= seed << 13; seed >>>= 0;
    seed ^= seed >>> 17;
    seed ^= seed << 5; seed >>>= 0;
    return seed;
  };
  const lines = ['n,tau'];
  for (const fixed of [27, 8400511, 63728127, N]) {
    if (fixed >= 2 && fixed <= N) lines.push(`${fixed},${tau[fixed]}`);
  }
  for (let i = 0; i < 5000; i++) {
    const n = 2 + (rnd() % (N - 1));
    lines.push(`${n},${tau[n]}`);
  }
  fs.writeFileSync(sampleOut, lines.join('\n') + '\n');
}

const acc = Array.from({length: 10}, newAcc);
// Decade bins: [2,9], [10,99], ..., with the final bin capped at N.
// If N is itself a power of ten (e.g. 10^8), that endpoint belongs to the
// preceding decade's bin (10^7..10^8 inclusive).
let maxD = Math.floor(Math.log10(N) + 1e-12);
if (Math.abs(10 ** maxD - N) < 1e-9) maxD--;
let d = 0, bound = 10;
for (let n = 2; n <= N; n++) {
  while (n >= bound && d < maxD) { d++; bound *= 10; }
  addAcc(acc[d], n, tau[n]);
}
const t2 = process.hrtime.bigint();
const total = newAcc();
for (let i = 0; i < 10; i++) if (acc[i].count) combineAcc(total, acc[i]);

const outDir = path.join('experiments', 'pilot-records-4', 'out');
fs.mkdirSync(outDir, {recursive: true});
fs.writeFileSync(path.join(outDir, `by_decade_N${N}.csv`), csvHeader() +
  acc.map((a, i) => {
    if (!a.count) return '';
    const lo = i === 0 ? 2 : 10 ** i;
    let hi = i === maxD ? N : 10 ** (i + 1) - 1;
    return csvRow('1e' + i, lo, hi, a);
  }).join(''));
fs.writeFileSync(path.join(outDir, `overall_N${N}.csv`), csvHeader() + csvRow('overall', 2, N, total));

const buildS = Number(t1 - t0) / 1e9;
const statsS = Number(t2 - t1) / 1e9;
const mr = mean(total.sumRatio.value(), total.count);
const sr = popsd(total.sumRatio.value(), total.sumRatio2.value(), total.count);
const mz = mean(total.sumZ.value(), total.count);
const sz = popsd(total.sumZ.value(), total.sumZ2.value(), total.count);
console.log(`N=${N} count=${total.count} odd_count=${total.oddCount}`);
console.log(`mean_steps=${(total.sumSteps.value() / total.count).toFixed(15)} mean_steps_over_ln=${mr.toFixed(15)} sd_steps_over_ln=${sr.toFixed(15)}`);
console.log(`mean_z=${mz.toFixed(15)} sd_z=${sz.toFixed(15)}`);
console.log(`within_1046ln=${total.within} share_1046ln=${(total.within / total.count).toFixed(15)}`);
console.log(`odd_within_1046ln=${total.oddWithin} odd_share_1046ln=${(total.oddWithin / total.oddCount).toFixed(15)}`);
console.log(`max_steps=${total.maxSteps} argmax_n=${total.argmax}`);
console.log(`timing build_tau_s=${buildS.toFixed(6)} stats_s=${statsS.toFixed(6)} total_s=${(buildS + statsS).toFixed(6)}`);
