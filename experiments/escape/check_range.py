"""Finite complements to the Lean separation theorem, with arbitrary-size integers."""

import argparse
from pathlib import Path
import runpy


def separation(B, n):
    """Exhibit the lower exponent in Calibration.checkNeighbors for every d."""
    a, b = 3 * B + 2 * n, 3 * B
    assert 2 * n < b
    p = 1
    for d in range(1, n + 1):
        t = 1 << d
        if 3 * p < t:
            p *= 3
        assert a * p < b * t and a * t < 3 * b * p
    print(f"Separation passed: B={B}, dates through {n}", flush=True)


def descent_cover(B, cap):
    """Compress the finite descent checks by ordinary residue classes modulo 2^k."""
    stack = [(1, 1, 1, 0)]
    checked = leaves = 0
    latest = (2, 1)
    while stack:
        r, y, p, k = stack.pop()
        # At depth k, T^k(r + 2^k t) = y + p t for all t >= 0.
        if y < r:
            assert p < 1 << k
            leaves += 1
            checked += 1 + ((B - r) >> k)
            if k > latest[0]:
                latest = k, r
            continue
        q = 1 << k
        if q + r > B:
            # Only the least representative remains, so no more branching.
            if r == 1:
                assert k >= 2
                checked += 1  # 1, 2, 1
                continue
            while y >= r and k < cap:
                y = (3 * y + 1) // 2 if y & 1 else y // 2
                k += 1
            assert y < r and k <= cap, (r, k)
            if k > latest[0]:
                latest = k, r
            leaves += 1
            checked += 1
            continue
        assert k < cap
        # The two child representatives differ by 2^k. Their states differ by p.
        z = y + p
        if y & 1:
            stack.append((r + q, z // 2, p, k + 1))
            stack.append((r, (3 * y + 1) // 2, 3 * p, k + 1))
        else:
            stack.append((r + q, (3 * z + 1) // 2, 3 * p, k + 1))
            stack.append((r, y // 2, p, k + 1))
    assert checked == B and latest[0] <= cap
    print(
        f"Cover through {B}: {leaves} leaves plus start 1, latest certified drop {latest}",
        flush=True,
    )
    return latest[0]


def base():
    # Isolated execution also works with python3 -I. Only the adjacent local file is loaded.
    compare = runpy.run_path(str(Path(__file__).with_name("check_origins.py")))[
        "compare"
    ]
    cap = 192
    B = 1 << 16
    for n, (first, best) in enumerate(compare(B, cap, True)):
        assert first == best, (n, first ^ best)
    print(f"The two lists agree for x through {B}, 0 <= n <= {cap}.", flush=True)
    separation(B, cap)
    assert descent_cover(1 << 20, cap) <= cap
    separation(1 << 20, 1024)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    base()
    if args.extended:
        assert descent_cover(1 << 31, 1024) <= 1024
        separation(1 << 31, 50000)
        print("Finite complement passed through date 50000.")
    else:
        print("Finite complement passed through date 1024.")
