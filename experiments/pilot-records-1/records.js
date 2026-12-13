#!/usr/bin/env node
'use strict';
// Cached total-stopping-time record finder.
// Usage: node records.js <limit_exclusive> <records.tsv> [log.tsv]
// Semantics: ordinary Collatz steps; delay(1)=0. Finds n with delay(n) strictly
// greater than the delay of every smaller positive integer. Uses a Uint16Array
// table for n < limit (guard: any delay >= 65535 is an error).
const fs = require('fs');
const limitArg = process.argv[2];
const outPath = process.argv[3] || 'records.tsv';
const logPath = process.argv[4] || null;
if (!limitArg) { console.error('usage: node records.js <limit_exclusive> <records.tsv> [log.tsv]'); process.exit(2); }
const limit = Number(limitArg);
if (!Number.isSafeInteger(limit) || limit < 2 || limit > 4000000000) {
  console.error('limit must be an integer in [2, 4000000000]'); process.exit(2);
}
const t0 = process.hrtime.bigint();
const cache = new Uint16Array(limit); // index 0..limit-1; cache[1] = 0
const path = new Float64Array(1 << 20); // orbit values can exceed 2^32; doubles are exact below 2^53
const MAXSAFE = Number.MAX_SAFE_INTEGER;
let maxPath = 0, bigintFallbacks = 0;
const records = [];
function addRecord(n, d) {
  if (d >= 65535) throw new Error(`delay ${d} does not fit Uint16 at n=${n}`);
  records.push([n, d]);
}
// The OEIS A006877 convention includes 1 as the first record (delay 0).
let best = 0;
addRecord(1, 0);
for (let n = 2; n < limit; n++) {
  let d;
  if ((n % 2) === 0) {
    d = cache[n >>> 1] + 1;
    cache[n] = d;
  } else {
    d = cache[n];
    if (d === 0) {
      let x = n;
      let steps = 0;
      let plen = 0;
      let base;
      while (x !== 1 && (x >= limit || cache[x] === 0)) {
        if (plen >= path.length) throw new Error(`path overflow at n=${n}`);
        path[plen++] = x;
        if ((x % 2) === 1) {
          if (x > MAXSAFE / 3) {
            // Exact BigInt continuation for the rare orbit excursion above 2^53.
            bigintFallbacks++;
            let bx = BigInt(x);
            let bsteps = 0;
            for (;;) {
              if (bx === 1n) { base = 0; break; }
              if (bx < BigInt(limit)) {
                const v = cache[Number(bx)];
                if (v !== 0) { base = v; break; }
              }
              if ((bx % 2n) === 1n) bx = 3n * bx + 1n;
              else bx /= 2n;
              bsteps++;
            }
            steps += bsteps;
            break;
          }
          x = 3 * x + 1;
        } else {
          x = x / 2;
        }
        steps++;
        if (steps >= 65535) throw new Error(`delay overflow at n=${n}`);
      }
      if (plen > maxPath) maxPath = plen;
      if (base === undefined) base = (x === 1) ? 0 : cache[x];
      d = base + steps;
      // Back-fill the walked path. The last path entry is one step from x.
      let dd = base + 1;
      for (let i = plen - 1; i >= 0; i--) {
        const v = path[i];
        if (v < limit) cache[v] = dd;
        dd++;
      }
    }
  }
  if (d >= 65535) throw new Error(`delay ${d} does not fit Uint16 at n=${n}`);
  if (d > best) {
    best = d;
    addRecord(n, d);
  }
}
const t1 = process.hrtime.bigint();
const elapsedMs = Number(t1 - t0) / 1e6;
const ru = process.resourceUsage();
let lines = '# n\tdelay(total_stopping_time)\n';
for (const [n, d] of records) lines += `${n}\t${d}\n`;
fs.writeFileSync(outPath, lines);
let summary = `limit_exclusive\t${limit}\nrecords\t${records.length}\nmax_delay\t${best}\nmax_record_start\t${records[records.length-1][0]}\nmax_path_temporary\t${maxPath}\nbigint_fallbacks\t${bigintFallbacks}\nelapsed_ms\t${elapsedMs.toFixed(3)}\nmax_rss_kb\t${ru.maxRSS}\nuser_cpu_ms\t${(ru.userCPUTime/1000).toFixed(3)}\nsystem_cpu_ms\t${(ru.systemCPUTime/1000).toFixed(3)}\n`;
if (logPath) fs.writeFileSync(logPath, summary);
process.stdout.write(summary);
