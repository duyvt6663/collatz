#!/usr/bin/env python3
"""Independent Python re-implementation of E01 (delay/peak records below a bound).

This is intentionally not a translation of tools/collatz.c.  It computes total
stopping time and orbit maximum with a memoisation trick:

    for n = 2, 3, ..., limit:
        walk n forward until the first value x < n is reached;
        then delay[n] = steps_walked + delay[x]
             peak[n]  = max(values seen on the walk, peak[x]).

The arrays delay[] and peak[] use compact fixed-width storage (uint32/uint64)
because a Python list of 10^7 ints uses far more memory.  Python ints are used
for the orbit arithmetic itself, so there is no 64-bit overflow risk.

Record emission mirrors E01: strict new maxima only, with delay checked before
peak at the same n, starting from best_delay = best_peak = 0.

Usage:
    python3 records_py.py --limit 10000000 --out reproduced.tsv \
        --compare tools/records-1e7.tsv --report-json report.json
"""
from __future__ import annotations

import argparse
import hashlib
import json
import resource
import sys
import time
from array import array
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def build_tables(limit: int) -> tuple[array, array]:
    """Return (delay, peak) indexed by n, for 0 <= n <= limit.

    delay[n] = number of Collatz steps needed to reach 1 (total stopping time).
    peak[n]  = largest integer on n's orbit, including n itself.
    """
    delay = array("I", [0]) * (limit + 1)
    peak = array("Q", [0]) * (limit + 1)
    if limit >= 1:
        peak[1] = 1

    for n in range(2, limit + 1):
        x = n
        steps = 0
        mx = n
        # Walk only until a smaller starting value is reached; its table entry
        # is already final because n is processed in increasing order.
        while x >= n:
            if x & 1:
                x = 3 * x + 1
            else:
                x >>= 1
            steps += 1
            if x > mx:
                mx = x
        d = steps + delay[x]
        p = peak[x]
        delay[n] = d
        peak[n] = mx if mx > p else p

    return delay, peak


def emit_records(delay: array, peak: array, limit: int, out_path: Path) -> int:
    """Write the E01-format TSV and return the number of strict record lines."""
    best_delay = 0
    best_peak = 0
    records = 0
    with out_path.open("w", encoding="ascii", newline="\n") as f:
        f.write("kind\tn\tvalue\n")
        for n in range(1, limit + 1):
            d = delay[n]
            p = peak[n]
            if d > best_delay:
                f.write(f"delay\t{n}\t{d}\n")
                best_delay = d
                records += 1
            if p > best_peak:
                f.write(f"peak\t{n}\t{p}\n")
                best_peak = p
                records += 1
    return records


def parse_records(path: Path) -> list[tuple[str, int, int]]:
    rows: list[tuple[str, int, int]] = []
    with path.open("r", encoding="ascii") as f:
        header = f.readline().rstrip("\n")
        if header != "kind\tn\tvalue":
            raise ValueError(f"unexpected header in {path}: {header!r}")
        for line in f:
            kind, n_s, value_s = line.rstrip("\n").split("\t")
            if kind not in ("delay", "peak"):
                raise ValueError(f"unexpected kind in {path}: {kind!r}")
            rows.append((kind, int(n_s), int(value_s)))
    return rows


def direct_orbit(n: int) -> tuple[int, int]:
    """Uncached, direct simulation of the full orbit of n to 1."""
    x = n
    steps = 0
    peak = n
    while x != 1:
        x = 3 * x + 1 if x & 1 else x >> 1
        if x > peak:
            peak = x
        steps += 1
    return steps, peak


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=10_000_000)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--compare", type=Path, default=None,
                    help="reference TSV to compare against byte-for-byte")
    ap.add_argument("--report-json", type=Path, default=None)
    args = ap.parse_args()

    if args.limit < 1:
        ap.error("--limit must be positive")

    t0 = time.perf_counter()
    delay, peak = build_tables(args.limit)
    t_tables = time.perf_counter() - t0

    t1 = time.perf_counter()
    records = emit_records(delay, peak, args.limit, args.out)
    t_emit = time.perf_counter() - t1

    report: dict[str, object] = {
        "limit": args.limit,
        "records": records,
        "out": str(args.out),
        "out_sha256": sha256_file(args.out),
        "seconds_build_tables": round(t_tables, 3),
        "seconds_emit_records": round(t_emit, 3),
        "seconds_total": round(time.perf_counter() - t0, 3),
        "max_rss_kib": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
        "python": sys.version.split()[0],
    }

    if args.compare is not None:
        same = args.out.read_bytes() == args.compare.read_bytes()
        ref_rows = parse_records(args.compare)
        our_rows = parse_records(args.out)
        direct_ok = 0
        direct_fail: list[str] = []
        for kind, n, value in ref_rows:
            steps, pk = direct_orbit(n)
            actual = steps if kind == "delay" else pk
            if actual == value:
                direct_ok += 1
            else:
                direct_fail.append(f"{kind}\t{n}\t{value}\tgot={actual}")
        report.update({
            "compare": str(args.compare),
            "compare_sha256": sha256_file(args.compare),
            "byte_for_byte_equal": same,
            "reference_record_lines": len(ref_rows),
            "our_record_lines": len(our_rows),
            "record_lines_equal": ref_rows == our_rows,
            "direct_orbit_checks_ok": direct_ok,
            "direct_orbit_checks_failed": direct_fail,
        })

    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    if args.report_json is not None:
        args.report_json.write_text(text + "\n", encoding="utf-8")
    ok = True
    if "byte_for_byte_equal" in report and not report["byte_for_byte_equal"]:
        ok = False
    if "direct_orbit_checks_failed" in report and report["direct_orbit_checks_failed"]:
        ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
