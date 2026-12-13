#!/usr/bin/env python3
"""Exhaustive glide (stopping-time) records below a bound, with a residue sieve.

Definitions
-----------
T(n) = n/2 for even n, 3n+1 for odd n (the standard Collatz map).
glide(n) = first k >= 1 with T^k(n) < n.  n = 1 has no such k.

Sieve
-----
For a modulus 2^K and an odd residue r in [0, 2^K), simulate the first K
steps of r.  If at some step j <= K the prefix has o odd steps and e even
steps, then for any n = r + 2^K m (m >= 0) the same first j parities occur and

    T^j(n) - n = T^j(r) - r - 2^(K-e) (2^e - 3^o) m.

So if 3^o < 2^e and T^j(r) < r, every n in the class has glide <= j <= K.
Such a class can be skipped whenever the current record is at least K: a
skipped n cannot set a new record.  The remaining (hard) odd residues are
enumerated exactly and their glides are computed.

The script is intended to be run with the numpy-enabled interpreter
/opt/mini/bin/python.
"""

from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import os
import sys
import time
from pathlib import Path

import numpy as np

UINT64_MAX = (1 << 64) - 1
MUL3_LIMIT = UINT64_MAX // 3


def _powers_up_to(k: int) -> tuple[np.ndarray, np.ndarray]:
    return (
        np.array([3 ** i for i in range(k + 2)], dtype=np.uint64),
        np.array([1 << i for i in range(k + 2)], dtype=np.uint64),
    )


def build_hard_residues(k: int) -> tuple[np.ndarray, dict]:
    """Return the odd residues mod 2^k that the one-representative sieve
    cannot certify, plus diagnostic counts.  The argument k must be small
    enough that 3*x+1 stays below 2^64 while simulating k steps (k <= 32 is
    comfortably safe for the residues here)."""
    mod = 1 << k
    t0 = time.time()
    r = np.arange(1, mod, 2, dtype=np.uint64)
    x = r.copy()
    p3, p2 = _powers_up_to(k)
    odd_count = np.zeros(r.shape, dtype=np.uint8)
    even_count = np.zeros(r.shape, dtype=np.uint8)
    easy = np.zeros(r.shape, dtype=bool)

    for _step in range(1, k + 1):
        odd = (x & 1).astype(bool)
        odd_count[odd] += 1
        even_count[~odd] += 1
        x[odd] = 3 * x[odd] + 1
        x[~odd] >>= 1
        # Guarantee: coefficient below one, and the smallest representative
        # already descends; then every member of the class descends by here.
        easy |= (p3[odd_count] < p2[even_count]) & (x < r)

    hard = r[~easy].copy()
    stats = {
        "K": k,
        "modulus": mod,
        "odd_residue_classes": int(r.size),
        "easy_odd_classes": int(easy.sum()),
        "hard_odd_classes": int(hard.size),
        "easy_fraction_of_odd_classes": float(easy.mean()),
        "hard_fraction_of_odd_classes": float((~easy).mean()),
        "sieve_build_seconds": time.time() - t0,
    }
    return hard, stats


def exact_glide_python(n: int) -> int | None:
    """Reference glide with Python arbitrary-precision integers."""
    if n <= 1:
        return None
    x = n
    k = 0
    while True:
        x = (3 * x + 1) if (x & 1) else (x >> 1)
        k += 1
        if x < n:
            return k


def _find_local_records(n: np.ndarray, g: np.ndarray) -> list[tuple[int, int]]:
    """n must be sorted ascending.  Return (n, glide) where glide exceeds all
    earlier glides in this array.  g=0 entries are invalid/suspects and are
    ignored (they are handled by the caller)."""
    if n.size == 0:
        return []
    prevmax = np.empty(g.size, dtype=g.dtype)
    prevmax[0] = 0
    if g.size > 1:
        np.maximum.accumulate(g[:-1], out=prevmax[1:])
    mask = (g > 0) & (g > prevmax)
    idx = np.flatnonzero(mask)
    return [(int(n[i]), int(g[i])) for i in idx]


def _simulate_candidates(
    n: np.ndarray, max_steps: int = 65534
) -> tuple[np.ndarray, list[int], int, dict]:
    """Vectorised exact glide for a sorted array of candidate starts.

    Returns (glides, overflow_seeds, max_x_seen, diagnostics).  A seed is
    added to overflow_seeds if an odd x ever exceeds floor((2^64-1)/3); its
    vectorised result is then invalid and marked g=0.  The caller must
    recompute such starts with Python big integers.
    """
    t0 = time.time()
    N = n.size
    x = n.copy()
    done = np.zeros(N, dtype=bool)
    g = np.zeros(N, dtype=np.uint16)
    overflow_seeds: list[int] = []
    max_x = 0
    step = 0
    while not done.all():
        step += 1
        if step > max_steps:
            raise RuntimeError(f"exceeded max_steps={max_steps}")
        idx = ~done
        xa = x[idx]
        na = n[idx]
        odd = (xa & 1).astype(bool)
        bad = odd & (xa > MUL3_LIMIT)
        if bad.any():
            overflow_seeds.extend(int(v) for v in na[bad])
        # Values kept in uint64.  Suspects are marked done below and their
        # glides are discarded, so their wrapped values cannot affect records.
        xa[odd] = 3 * xa[odd] + 1
        xa[~odd] >>= 1
        x[idx] = xa
        curmax = int(xa.max())
        if curmax > max_x:
            max_x = curmax
        newly = idx & (x < n)
        if bad.any():
            bad_global = np.flatnonzero(idx)[bad]
            newly[bad_global] = True
        new_global = np.flatnonzero(newly)
        g[new_global] = step
        if bad.any():
            g[np.flatnonzero(idx)[bad]] = 0
        done |= newly
    diag = {
        "candidates": int(N),
        "max_steps_to_finish": int(step),
        "max_x_seen": int(max_x),
        "simulate_seconds": time.time() - t0,
    }
    return g, overflow_seeds, max_x, diag


_HARD: np.ndarray | None = None
_K: int | None = None
_MOD: int | None = None


def _worker(task: tuple[int, int, int, int]) -> dict:
    """Process the aligned half-open interval [lo, hi)."""
    task_id, lo, hi, blocks_per_task = task
    assert _HARD is not None and _K is not None and _MOD is not None
    t0 = time.time()
    blocks = (hi - lo) // _MOD
    if blocks <= 0 or lo % _MOD != 0 or hi % _MOD != 0:
        raise ValueError("worker interval must contain whole aligned blocks")
    bases = lo + np.arange(blocks, dtype=np.uint64) * np.uint64(_MOD)
    n = (bases[:, None] + _HARD[None, :]).ravel()
    # n is ascending because bases are ascending and _HARD is sorted.
    g, overflow_seeds, max_x, diag = _simulate_candidates(n)
    records = _find_local_records(n, g)
    return {
        "task_id": task_id,
        "lo": lo,
        "hi": hi,
        "blocks": blocks,
        "candidate_count": int(n.size),
        "records": records,
        "overflow_seeds": overflow_seeds,
        "max_x": max_x,
        "worker_wall_seconds": time.time() - t0,
        **diag,
    }


def direct_scan(lo: int, hi: int) -> list[tuple[int, int]]:
    """Exact non-sieved scan of odd n in [max(3, lo), hi), plus n=2."""
    out: list[tuple[int, int]] = []
    if lo <= 2 < hi:
        out.append((2, 1))
    start = max(3, lo)
    if start % 2 == 0:
        start += 1
    n = np.arange(start, hi, 2, dtype=np.uint64)
    if n.size == 0:
        return out
    g, overflow_seeds, max_x, diag = _simulate_candidates(n)
    if overflow_seeds:
        raise RuntimeError(f"unexpected uint64 overflow in direct scan: {overflow_seeds[:5]}")
    recs = _find_local_records(n, g)
    # A local record relative to an empty prefix may be small; only keep the
    # true records by starting the running maximum at zero and walking n asc.
    best = 0
    for nn, gg in recs:
        if gg > best:
            out.append((nn, gg))
            best = gg
    return out


def merge_records(
    baseline: list[tuple[int, int]], candidates: list[tuple[int, int]]
) -> list[tuple[int, int]]:
    recs = list(baseline)
    best = recs[-1][1] if recs else 0
    for n, g in sorted(candidates, key=lambda t: t[0]):
        if g > best:
            recs.append((n, g))
            best = g
    return recs


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=1 << 32)
    ap.add_argument("--K", type=int, default=24)
    ap.add_argument("--blocks-per-task", type=int, default=8)
    ap.add_argument("--workers", type=int, default=min(32, os.cpu_count() or 1))
    ap.add_argument("--outdir", default="out/pilot-records-3")
    ap.add_argument("--tag", default="full")
    ap.add_argument("--bootstrap", type=int, default=1 << 24,
                    help="directly scan below this bound (must be a multiple of 2^K)")
    args = ap.parse_args(argv)

    if args.bootstrap % (1 << args.K) != 0:
        raise SystemExit("--bootstrap must be a multiple of 2^K")
    if args.limit % (1 << args.K) != 0:
        raise SystemExit("--limit must be a multiple of 2^K")
    outdir = Path(args.outdir)
    outdir.mkdir(parents=True, exist_ok=True)
    run_t0 = time.time()

    global _HARD, _K, _MOD
    _K = args.K
    _MOD = 1 << args.K

    log_lines: list[str] = []

    def log(msg: str) -> None:
        print(msg, flush=True)
        log_lines.append(msg)

    log(f"start limit={args.limit} K={args.K} blocks_per_task={args.blocks_per_task} workers={args.workers}")
    t = time.time()
    bootstrap_records = direct_scan(0, args.bootstrap)
    bootstrap_seconds = time.time() - t
    log(f"bootstrap direct scan [0,{args.bootstrap}) seconds={bootstrap_seconds:.6f} records={bootstrap_records}")
    if not bootstrap_records:
        raise SystemExit("bootstrap produced no records")
    bootstrap_best = bootstrap_records[-1][1]
    if bootstrap_best <= args.K:
        raise SystemExit("bootstrap record is not larger than K; sieve safety fails")

    t = time.time()
    _HARD, sieve_stats = build_hard_residues(args.K)
    sieve_seconds = time.time() - t
    log(f"sieve {json.dumps(sieve_stats, sort_keys=True)}")
    np.save(outdir / f"hard_residues_K{args.K}.npy", _HARD)

    tasks: list[tuple[int, int, int, int]] = []
    block = _MOD
    task_span = _MOD * args.blocks_per_task
    lo = args.bootstrap
    tid = 0
    while lo < args.limit:
        hi = min(lo + task_span, args.limit)
        if hi % _MOD != 0:
            raise SystemExit("internal error: unaligned task end")
        tasks.append((tid, lo, hi, args.blocks_per_task))
        tid += 1
        lo = hi
    log(f"tasks={len(tasks)} task_span={task_span}")

    t = time.time()
    ctx = mp.get_context("fork")
    with ctx.Pool(processes=args.workers) as pool:
        results = pool.map(_worker, tasks, chunksize=1)
    parallel_seconds = time.time() - t
    worker_wall_sum = sum(r["worker_wall_seconds"] for r in results)
    worker_wall_max = max(r["worker_wall_seconds"] for r in results)
    log(f"parallel scan seconds={parallel_seconds:.6f} worker_wall_sum={worker_wall_sum:.6f} "
        f"worker_wall_max={worker_wall_max:.6f}")

    candidate_total = sum(r["candidate_count"] for r in results)
    all_records: list[tuple[int, int]] = []
    overflow_seeds: list[int] = []
    for r in results:
        all_records.extend(r["records"])
        overflow_seeds.extend(r["overflow_seeds"])
    overflow_seeds = sorted(set(overflow_seeds))
    log(f"candidate_total={candidate_total} local_record_count={len(all_records)} "
        f"overflow_seed_count={len(overflow_seeds)}")

    # Recompute any uint64-suspect start independently.
    fallback_records: list[tuple[int, int]] = []
    fallback_details: list[dict] = []
    for seed in overflow_seeds:
        gg = exact_glide_python(seed)
        fallback_details.append({"n": seed, "glide": gg})
        if gg is not None:
            fallback_records.append((seed, gg))
    if overflow_seeds:
        log(f"fallback big-int records: {fallback_details}")

    merged = merge_records(bootstrap_records, all_records + fallback_records)
    # Independent big-int check of every surviving record value.
    record_checks: list[dict] = []
    for n, g in merged:
        got = exact_glide_python(n)
        record_checks.append({"n": n, "glide": g, "exact_glide": got, "ok": got == g})
    if not all(c["ok"] for c in record_checks):
        raise RuntimeError("independent big-int record check failed")

    total_seconds = time.time() - run_t0
    timing = {
        "limit": args.limit,
        "K": args.K,
        "workers": args.workers,
        "blocks_per_task": args.blocks_per_task,
        "bootstrap_seconds": bootstrap_seconds,
        "sieve_build_seconds": sieve_seconds,
        "parallel_scan_seconds": parallel_seconds,
        "worker_wall_seconds_sum": worker_wall_sum,
        "worker_wall_seconds_max": worker_wall_max,
        "total_wall_seconds": total_seconds,
        "candidate_total": candidate_total,
        "skipped_odd_candidates": (args.limit - args.bootstrap) // 2 - candidate_total,
        "local_record_count": len(all_records),
        "overflow_seed_count": len(overflow_seeds),
    }
    (outdir / f"timing_{args.tag}.json").write_text(json.dumps(timing, indent=1) + "\n")
    (outdir / f"sieve_{args.tag}.json").write_text(json.dumps(sieve_stats, indent=1) + "\n")
    with (outdir / f"records_{args.tag}.csv").open("w") as f:
        f.write("n,glide\n")
        for n, g in merged:
            f.write(f"{n},{g}\n")
    (outdir / f"record_checks_{args.tag}.json").write_text(
        json.dumps(record_checks, indent=1) + "\n"
    )
    # per-task summary (without the potentially long record lists repeated)
    task_summary = [
        {k: v for k, v in r.items() if k not in ("records", "overflow_seeds")}
        | {"local_records": len(r["records"]), "overflow_seeds": len(r["overflow_seeds"])}
        for r in results
    ]
    (outdir / f"tasks_{args.tag}.json").write_text(json.dumps(task_summary, indent=1) + "\n")
    log(f"final records ({len(merged)}): {merged}")
    log(f"timing {json.dumps(timing, sort_keys=True)}")
    (outdir / f"run_{args.tag}.log").write_text("\n".join(log_lines) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
