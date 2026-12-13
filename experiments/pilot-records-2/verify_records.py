#!/usr/bin/env python3
"""Independent arbitrary-precision re-check of reported peak records.

For every reported start n, walk the ordinary Collatz orbit with Python
integers (unbounded, hence at least 128-bit exact) and recompute the maximum.
Also enforce that no visited value reaches 2**128.  This checks the reported
peaks themselves; it does not by itself re-prove exhaustiveness of the scan.
"""
import argparse, csv, hashlib, json, time

TWO128 = 1 << 128

def orbit_peak(n):
    x = n
    peak = n
    steps = 0
    max_seen = n
    while x != 1:
        if x & 1:
            x = 3*x + 1
        else:
            x >>= 1
        steps += 1
        if x > peak:
            peak = x
        if x > max_seen:
            max_seen = x
        if x >= TWO128:
            raise OverflowError(f"orbit from {n} reached >= 2**128")
    return peak, steps, max_seen.bit_length()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tsv", required=True)
    ap.add_argument("--out-json", required=True)
    ap.add_argument("--max-n", type=int, default=None)
    args = ap.parse_args()
    with open(args.tsv, newline="") as f:
        rows = [(int(r["n"]), int(r["peak"])) for r in csv.DictReader(f, delimiter="\t")]
    if args.max_n is not None:
        rows = [r for r in rows if r[0] < args.max_n]
    t0 = time.time()
    failures = []
    checked = []
    prev_n = -1
    prev_p = -1
    for n, expected in rows:
        if n <= prev_n:
            failures.append({"n": n, "error": "n not strictly increasing"})
        if expected <= prev_p:
            failures.append({"n": n, "error": "peak not strictly increasing"})
        prev_n, prev_p = n, expected
        peak, steps, bits = orbit_peak(n)
        if peak != expected:
            failures.append({"n": n, "expected": expected, "computed": peak})
        if expected >= TWO128:
            failures.append({"n": n, "error": "reported peak >= 2**128"})
        checked.append({"n": n, "peak": peak, "steps": steps, "max_bit_length": bits})
    wall = time.time() - t0
    digest = hashlib.sha256(open(args.tsv, "rb").read()).hexdigest()
    result = {
        "tsv": args.tsv,
        "tsv_sha256": digest,
        "n_rows": len(rows),
        "max_n": rows[-1][0] if rows else None,
        "max_peak": rows[-1][1] if rows else None,
        "max_peak_bit_length": rows[-1][1].bit_length() if rows else None,
        "max_visited_bit_length": max((c["max_bit_length"] for c in checked), default=0),
        "all_recomputed_peaks_equal": not failures,
        "failures": failures,
        "verify_wall_seconds": wall,
        "arithmetic": "Python arbitrary-precision ints; each visited value asserted < 2**128",
        "records": checked,
    }
    with open(args.out_json, "w") as f:
        json.dump(result, f, indent=2)
    print(json.dumps({k: v for k, v in result.items() if k != "records"}, indent=2))
    if failures:
        raise SystemExit(1)

if __name__ == "__main__":
    main()
