// Scan n=2..N for the values where 10.46*ln(n) is closest to an integer.
// This backs the four high-precision threshold checks in
// verify_threshold_precision.py.  Run: node find_threshold_boundaries.js 100000000
'use strict';
const N = Number(process.argv[2]);
if (!Number.isSafeInteger(N) || N < 2) {
  console.error('usage: node find_threshold_boundaries.js N   (N >= 2)');
  process.exit(2);
}
let min = Infinity, argmin = 0;
const near = [];
for (let n = 2; n <= N; n++) {
  const x = 10.46 * Math.log(n);
  const frac = x - Math.floor(x);
  const dist = Math.min(frac, 1 - frac);
  if (dist < min) { min = dist; argmin = n; }
  if (dist < 1e-8) near.push([n, x, dist]);
}
console.log(`min_fractional_distance_to_integer=${min} at_n=${argmin}`);
console.log(`count_within_1e-8=${near.length}`);
for (const [n, x, dist] of near) {
  console.log(`n=${n} threshold=${x.toPrecision(17)} distance=${dist.toExponential(6)}`);
}
