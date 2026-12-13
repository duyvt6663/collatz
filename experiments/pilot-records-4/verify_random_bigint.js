// Independent BigInt spot-check: recompute ordinary total stopping times by
// direct orbit iteration (no memoization) for a sample emitted by
// collatz_stats.js, and compare every sampled tau.
'use strict';
const fs = require('fs');
if (process.argv.length !== 3) {
  console.error('usage: node verify_random_bigint.js sample.csv');
  process.exit(2);
}
const lines = fs.readFileSync(process.argv[2], 'utf8').trim().split('\n').slice(1);
let checked = 0, mismatches = 0;
let maxSteps = 0, argmax = 0;
for (const line of lines) {
  const [ns, ts] = line.split(',');
  const n0 = Number(ns);
  let x = BigInt(n0), s = 0;
  while (x !== 1n) {
    x = (x & 1n) ? 3n * x + 1n : x / 2n;
    s++;
  }
  checked++;
  if (s !== Number(ts)) {
    if (mismatches < 10) console.error(`MISMATCH n=${n0} direct=${s} stored=${ts}`);
    mismatches++;
  }
  if (s > maxSteps) { maxSteps = s; argmax = n0; }
}
console.log(`checked=${checked} mismatches=${mismatches} max_direct_steps_in_sample=${maxSteps} at n=${argmax}`);
process.exit(mismatches === 0 ? 0 : 1);
