#!/usr/bin/env python3
"""Exhaustive peak (maximum-excursion) record scan for n < N.

Strategy
--------
1. Precompute the exact orbit maximum P(m) for every 1 <= m < C, using a
   vectorised direct Collatz walk.  Stored in a uint64 memmap.
2. For n >= C, follow the orbit only until it first drops below C; then
   P(n) = max(visited values, P(x)).  This is exact and avoids walking each
   orbit all the way to 1.
3. Every n is covered; each worker reports its *local* peak records.  A
   global record must be a local record, so merging local-record lists in
   increasing n and keeping running maxima gives all global records.
4. Every odd step checks x <= (2^64-2)//3 before computing 3x+1.  If any
   orbit value would overflow uint64 the run aborts rather than wrapping.
   (For n < 10^9 the observed maximum is far below 2^64; see RESULT.md.)

This file intentionally does not claim anything about the Collatz
conjecture.  It only reports finite, reproducible record data.
"""
import argparse, json, os, time, math, sys
import numpy as np
import multiprocessing as mp

U1 = np.uint64(1)
U3 = np.uint64(3)
U64MAX = np.uint64(0xFFFFFFFFFFFFFFFF)
ODD_UPDATE_LIMIT = np.uint64((2**64 - 2)//3)  # 3*x+1 <= 2^64-1


def init_worker():
    os.environ.setdefault('OMP_NUM_THREADS','1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
    os.environ.setdefault('MKL_NUM_THREADS','1')


def ranges_split(lo, hi, parts, min_size=1):
    if hi <= lo:
        return []
    parts = max(1, min(parts, (hi-lo)//min_size + (1 if (hi-lo)%min_size else 0)))
    step = (hi-lo + parts - 1)//parts
    return [(a, min(a+step, hi)) for a in range(lo, hi, step)]


def scan_chunk_for_records(peak, ns, local_max):
    """Return (new_local_max, [(n, peak), ...]) for one ascending chunk."""
    out = []
    # peak values are unique enough to use a simple vectorised candidate filter:
    # running_max[i] = max(peak[:i]), then local records are peak[i] > running_max[i-1].
    # cummax on a 1e6 uint64 array is cheap compared with the Collatz walk.
    cm = np.maximum.accumulate(peak)
    prev = np.empty_like(cm)
    prev[0] = np.uint64(local_max)
    prev[1:] = cm[:-1]
    idx = np.nonzero(peak > prev)[0]
    for i in idx:
        local_max = int(peak[i])
        out.append((int(ns[i]), local_max))
    return local_max, out


def sweep_direct(lo, hi, ftab_path, chunk_size):
    """Compute P(n) directly to 1 for n in [lo,hi); write P into memmap."""
    ftab = np.memmap(ftab_path, mode='r+', dtype=np.uint64)
    local_max = 0
    cand = []
    ops = 0
    max_seen = 0
    for clo in range(lo, hi, chunk_size):
        chi = min(clo+chunk_size, hi)
        ns = np.arange(clo, chi, dtype=np.uint64)
        x = ns.copy()
        peak = ns.copy()
        while True:
            active = x != U1
            if not active.any():
                break
            xa = x[active]; pa = peak[active]
            odd = (xa & U1) != 0
            if np.any(odd & (xa > ODD_UPDATE_LIMIT)):
                bad = int(xa[np.nonzero(odd & (xa > ODD_UPDATE_LIMIT))[0][0]])
                raise OverflowError(f'uint64 overflow guard at n-range {lo}:{hi}, x={bad}')
            xa = np.where(odd, xa*U3 + U1, xa >> U1)
            pa = np.maximum(pa, xa)
            x[active] = xa; peak[active] = pa
            ops += int(xa.size)
        ftab[clo:chi] = peak
        m = int(peak.max()) if peak.size else 0
        if m > max_seen: max_seen = m
        local_max, more = scan_chunk_for_records(peak, ns, local_max)
        cand.extend(more)
    return dict(kind='direct', lo=lo, hi=hi, candidates=cand, ops=ops, max_seen=max_seen)


def sweep_with_table(lo, hi, C, ftab_path, chunk_size):
    """For n in [lo,hi) with lo>=C, walk only until x<C, then use P(x)."""
    ftab = np.memmap(ftab_path, mode='r', dtype=np.uint64)
    local_max = 0
    cand = []
    ops = 0
    max_seen = 0
    CU = np.uint64(C)
    for clo in range(lo, hi, chunk_size):
        chi = min(clo+chunk_size, hi)
        ns = np.arange(clo, chi, dtype=np.uint64)
        x = ns.copy()
        peak = ns.copy()
        while True:
            active = x >= CU
            if not active.any():
                break
            xa = x[active]; pa = peak[active]
            odd = (xa & U1) != 0
            if np.any(odd & (xa > ODD_UPDATE_LIMIT)):
                bad = int(xa[np.nonzero(odd & (xa > ODD_UPDATE_LIMIT))[0][0]])
                raise OverflowError(f'uint64 overflow guard at n-range {lo}:{hi}, x={bad}')
            xa = np.where(odd, xa*U3 + U1, xa >> U1)
            pa = np.maximum(pa, xa)
            x[active] = xa; peak[active] = pa
            ops += int(xa.size)
        # x is now < C; all such table entries have been computed.
        peak = np.maximum(peak, ftab[x])
        m = int(peak.max()) if peak.size else 0
        if m > max_seen: max_seen = m
        local_max, more = scan_chunk_for_records(peak, ns, local_max)
        cand.extend(more)
    return dict(kind='table', lo=lo, hi=hi, candidates=cand, ops=ops, max_seen=max_seen)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--N', type=int, default=1_000_000_000)
    ap.add_argument('--C', type=int, default=20_000_000,
                    help='table cutoff; P(n) precomputed for n<C')
    ap.add_argument('--chunk', type=int, default=1_000_000)
    ap.add_argument('--workers', type=int, default=min(48, os.cpu_count() or 1))
    ap.add_argument('--out', default='experiments/pilot-records-2/data')
    ap.add_argument('--label', default='records')
    args = ap.parse_args()
    N, C = args.N, args.C
    if not (2 <= C <= N):
        raise SystemExit('need 2 <= C <= N')
    os.makedirs(args.out, exist_ok=True)
    ftab_path = os.path.join(args.out, f'peaks_below_{C}.u64')
    # Create/zero the table (n=0 is unused).
    mm = np.memmap(ftab_path, mode='w+', dtype=np.uint64, shape=(C,))
    mm[:] = 0
    del mm

    t0 = time.time()
    ctx = mp.get_context('fork')
    jobs = []
    # precompute table
    for lo, hi in ranges_split(1, C, args.workers):
        jobs.append(('direct', lo, hi, None, None))
    # main sweep
    for lo, hi in ranges_split(C, N, args.workers):
        jobs.append(('table', lo, hi, C, ftab_path))

    results = []
    with ctx.Pool(processes=args.workers, initializer=init_worker) as pool:
        asyncs = []
        for kind, lo, hi, ccut, fpath in jobs:
            if kind == 'direct':
                asyncs.append(pool.apply_async(sweep_direct, (lo, hi, ftab_path, args.chunk)))
            else:
                asyncs.append(pool.apply_async(sweep_with_table, (lo, hi, ccut, fpath, args.chunk)))
        for i, a in enumerate(asyncs):
            r = a.get()
            results.append(r)
            done_ops = sum(x['ops'] for x in results)
            print(f"job {i+1}/{len(asyncs)} {r['kind']} [{r['lo']},{r['hi']}) "
                  f"cands={len(r['candidates'])} ops={r['ops']} total_ops={done_ops} "
                  f"elapsed={time.time()-t0:.2f}s", flush=True)

    # Table below C may contain records too; scan in ascending order.
    ftab = np.memmap(ftab_path, mode='r', dtype=np.uint64)
    local_max = 0
    cand_below = []
    step = 1_000_000
    for clo in range(1, C, step):
        chi = min(clo+step, C)
        peak = np.asarray(ftab[clo:chi])
        ns = np.arange(clo, chi, dtype=np.uint64)
        local_max, more = scan_chunk_for_records(peak, ns, local_max)
        cand_below.extend(more)
    all_cands = cand_below[:]
    for r in results:
        if r['kind'] != 'direct':  # direct candidates are inside cand_below
            all_cands.extend(r['candidates'])
    all_cands.sort(key=lambda z: z[0])
    records = []
    best = 0
    for n, p in all_cands:
        if p > best:
            best = p
            records.append((n, p))

    total_ops = sum(r['ops'] for r in results) + sum(
        # approximate: precompute ops are in direct results already; table scan ops not counted
        0 for _ in [])
    summary = dict(
        N=N, C=C, workers=args.workers, chunk=args.chunk,
        wall_seconds=time.time()-t0,
        total_orbit_ops=total_ops,
        records=records,
        n_records=len(records),
        max_peak=(records[-1][1] if records else 0),
        max_peak_n=(records[-1][0] if records else 0),
        max_peak_bit_length=(records[-1][1].bit_length() if records else 0),
        results=[{k:v for k,v in r.items() if k!='candidates'} |
                 {'n_candidates':len(r['candidates'])} for r in results],
    )
    out_json = os.path.join(args.out, f'{args.label}.json')
    out_tsv = os.path.join(args.out, f'{args.label}.tsv')
    with open(out_json, 'w') as f:
        json.dump(summary, f, indent=2)
    with open(out_tsv, 'w') as f:
        f.write('n\tpeak\n')
        for n, p in records:
            f.write(f'{n}\t{p}\n')
    print(json.dumps({k:v for k,v in summary.items() if k!='records'}, indent=2), flush=True)
    print(f'wrote {out_json} and {out_tsv}', flush=True)

if __name__ == '__main__':
    main()
