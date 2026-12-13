#!/usr/bin/env python3
"""Independent no-cache check of a small-N run of collatz_stats.js.

For every n in [2, M], count ordinary Collatz steps directly (no memoization,
no use of the JavaScript tau array), then recompute the same aggregate
statistics and compare them with the overall CSV emitted by the JavaScript run.
"""
import csv
import math
import sys


def steps_to_one(n: int) -> int:
    x = n
    s = 0
    while x != 1:
        x = 3 * x + 1 if x & 1 else x // 2
        s += 1
    return s


def main() -> int:
    if len(sys.argv) != 3:
        print("usage: verify_python_naive.py M overall_csv", file=sys.stderr)
        return 2
    M = int(sys.argv[1])
    csv_path = sys.argv[2]
    if M < 2:
        print("M must be >= 2", file=sys.stderr)
        return 2

    count = within = odd_count = odd_within = 0
    max_steps = 0
    argmax = 0
    ratios, ratios2, zs, zs2 = [], [], [], []
    odd_ratios, odd_ratios2, odd_zs, odd_zs2 = [], [], [], []
    total_steps = 0
    for n in range(2, M + 1):
        s = steps_to_one(n)
        total_steps += s
        L = math.log(n)
        r = s / L
        z = (s - 10.428 * L) / math.sqrt(L)
        w = 1 if s <= math.floor(10.46 * L) else 0
        count += 1
        within += w
        ratios.append(r)
        ratios2.append(r * r)
        zs.append(z)
        zs2.append(z * z)
        if n & 1:
            odd_count += 1
            odd_within += w
            odd_ratios.append(r)
            odd_ratios2.append(r * r)
            odd_zs.append(z)
            odd_zs2.append(z * z)
        if s > max_steps:
            max_steps, argmax = s, n

    def mean(xs):
        return math.fsum(xs) / len(xs)

    def popsd(xs, xs2):
        m = mean(xs)
        v = math.fsum(xs2) / len(xs2) - m * m
        return math.sqrt(max(v, 0.0))

    mr, sr = mean(ratios), popsd(ratios, ratios2)
    mz, sz = mean(zs), popsd(zs, zs2)
    omr, osr = mean(odd_ratios), popsd(odd_ratios, odd_ratios2)
    omz, osz = mean(odd_zs), popsd(odd_zs, odd_zs2)

    with open(csv_path, newline="") as f:
        rows = list(csv.DictReader(f))
    row = [r for r in rows if r["decade"] == "overall"][0]
    checks = {
        "count": (count, int(row["count"])),
        "odd_count": (odd_count, int(row["odd_count"])),
        "within_1046ln": (within, int(row["within_1046ln"])),
        "odd_within_1046ln": (odd_within, int(row["odd_within_1046ln"])),
        "max_steps": (max_steps, int(row["max_steps"])),
        "argmax_n": (argmax, int(row["argmax_n"])),
    }
    failures = []
    for name, (got, want) in checks.items():
        if got != want:
            failures.append(f"{name}: python={got} js={want}")
    numeric = {
        "mean_steps_over_ln": (mr, float(row["mean_steps_over_ln"])),
        "sd_steps_over_ln": (sr, float(row["sd_steps_over_ln"])),
        "mean_z": (mz, float(row["mean_z"])),
        "sd_z": (sz, float(row["sd_z"])),
        "odd_mean_steps_over_ln": (omr, float(row["odd_mean_steps_over_ln"])),
        "odd_sd_steps_over_ln": (osr, float(row["odd_sd_steps_over_ln"])),
        "odd_mean_z": (omz, float(row["odd_mean_z"])),
        "odd_sd_z": (osz, float(row["odd_sd_z"])),
    }
    for name, (got, want) in numeric.items():
        if abs(got - want) > 2e-12:
            failures.append(f"{name}: python={got:.17g} js={want:.17g}")

    print(f"independent no-cache Python verification for n=2..{M}")
    print(f"count={count} odd_count={odd_count} within={within} odd_within={odd_within} max_steps={max_steps} argmax_n={argmax}")
    print(f"mean_steps={total_steps/count:.15f} mean_ratio={mr:.15f} sd_ratio={sr:.15f} mean_z={mz:.15f} sd_z={sz:.15f}")
    print(f"odd_mean_ratio={omr:.15f} odd_sd_ratio={osr:.15f} odd_mean_z={omz:.15f} odd_sd_z={osz:.15f}")
    if failures:
        print("MISMATCHES:")
        for x in failures:
            print(" ", x)
        return 1
    print("PASS: all exact counts and all floating aggregates agree within 2e-12")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
