"""Cross-check the row counts, all attaining inputs and their actual runs."""

import csv
import re
import sys
from math import comb
from pathlib import Path

GRID = {74: 89, 78: 91, 125: 144, 203: 223, 333: 354, 532: 554, 852: 879}
HERE = Path(__file__).resolve().parent


def runs(x: int, blocks: int = 4) -> tuple[int, ...]:
    """Direct shortcut iteration, separate from the inverse search."""
    out = []
    for i in range(blocks):
        a = 0
        while x % 2:
            x = (3 * x + 1) // 2
            a += 1
        out.append(a)
        if i == blocks-1:
            break
        d = 0
        while x % 2 == 0:
            x //= 2
            d += 1
        out.append(d)
    return tuple(out)


def check_six() -> None:
    """Reconstruct the long-prefix classes and iterate every lift directly."""
    assert sum(runs(245444180127)[::2]) == 51
    assert sum(runs(28803820609710675932523601546820190207, 2)[::2]) == 130
    n = 1 << 29
    candidates = list(range((1 << 19) - 1, n, 1 << 19))
    for a in range(1, 19):
        u = pow(3, -a, n) << a
        candidates.append((u-1) % n)
        for ell in range(1, 29-a):
            period = min(1 << (19+ell), n)
            first = (u*(1-(1 << ell))-1) % period
            candidates.extend(range(first, n, period))
    assert len(candidates) == 19609
    assert all(x % 2 and 0 < x < n for x in candidates)
    peak = max(sum(runs(x, 6)[::2]) for x in candidates)
    assert peak == 49
    print(f"Six rises, {len(candidates)} exceptional replays, largest score {peak}.")


def check_pair843() -> None:
    """A tie or violation fixes the odd part of x+1 for each first fall."""
    best = trials = 0
    witness = None
    for a in range(1, 844):
        modulus = 1 << (851-a)
        inverse = pow(3, -a, modulus)
        # The final residue includes all larger values of ell.
        for ell in range(1, 851-a+1):
            k = inverse * (1 - (1 << ell)) % modulus
            x = (k << a) - 1
            if x >= 1 << 843:
                continue
            assert x > 0 and x % 2 == 1
            path = runs(x, 2)
            assert path[0] == a
            trials += 1
            if sum(path[::2]) > best:
                best = sum(path[::2])
                witness = x
    assert trials == 1372 and best == 851
    source = (HERE.parents[1] / "Collatz/MCycles/Pair843.lean").read_text()
    match = re.search(r"def winner843 : ℕ :=\s+([0-9]+)", source)
    assert match and witness == int(match[1]) and runs(witness, 2) == (426, 3, 425)
    print(f"Two rises at 843 bits, {trials} replays, maximum {best}.")


def check_seven() -> None:
    """Cross-check the seven-rise split using a forward parity tree."""
    def bound(d):
        return 14 + 2 * min(4, max(2, d))

    for d in (2, 3, 4):
        a = bound(d)
        assert 3**a * (2**30 + 24) < 2**(a+d+1+38)
        assert a + 51 <= 73
    short = best = 0
    seen = set()

    def visit(t, r, v, m, a, rises, previous_odd):
        # x = r + 2^t j maps to v + m j after t steps, m = 3^a.
        nonlocal short, best
        if t == 30 or a > bound(t-a):
            for x in range(r, 1 << 30, 1 << t):
                assert x % 2 == 1 and x not in seen
                seen.add(x)
                best = max(best, sum(runs(x, 7)[::2]))
            return
        for bit in (0, 1):
            u = v + bit*m
            odd = u % 2 == 1
            if rises == 3 and not odd:
                assert previous_odd and t-a >= 2 and a <= bound(t-a)
                short += 1 << (29-t)
            else:
                visit(t+1, r + (bit << t), (3*u+1)//2 if odd else u//2,
                      3*m if odd else m, a+odd, rises+(odd and not previous_odd), odd)

    visit(1, 1, 2, 3, 1, 1, True)
    assert short + len(seen) == 1 << 29
    assert (len(seen), best) == (159944, 50)
    print(f"Seven rises, {short} short cases, {len(seen)} direct replays, replay maximum {best}.")


def sizes(n: int, b: int) -> tuple[int, int, int]:
    """Count the independent rectangular ranges in the dyadic proof."""
    edge = n + comb(n - 1, 2)
    entries = joins = 0
    w = 1
    while 2*w + 2 <= n:
        limit = b + 1 - (w - 1)
        entries += 1 + comb(limit - 2, 2)
        for s in range(2, n - 2*w + 1):
            rises = (s - 2) // w + 1
            falls = min(n - s, 4*w) - 1
            stop = 4*w
            if n - s < 5*w - 1:
                edge += rises * falls
                stop = n + w - 1 - s
            # For each f the first fall can be 1 through min(f-1, falls).
            joins += rises * sum(min(f - 1, falls) for f in range(2*w, stop))
        w *= 2
    return entries, edge, joins


def check_prefix(n: int) -> None:
    """Reconstruct each early residue and test it by ordinary forward iteration."""
    bound = 1 << n
    step = 2 * pow(3, -1, bound)
    u = 1
    peak = tested = 0
    winners = set()
    for a in range(1, n+1):
        u = u * step % bound
        for ell in range(max(1, n-a)):
            # ell == 0 is the cutoff during the first rise or fall.
            x = (u - 1 - (u << ell if ell else 0)) % bound
            assert x % 2 == 1
            path = runs(x)
            total = sum(path[::2])
            tested += 1
            if total > peak:
                peak = total
                winners.clear()
            if total == peak:
                winners.add((x, path))
    count, score, word = {
        333: (55279, 348, (252, 3, 83, 1, 12, 2, 1)),
        532: (141247, 548, (370, 4, 171, 4, 2, 2, 5)),
    }[n]
    assert tested == n + comb(n-1, 2) == count
    source = (HERE.parents[1] / f"Collatz/FourRise/Size{n}/Boundary.lean").read_text()
    match = re.search(r"def firstWinner : ℕ :=\s+([0-9]+)", source)
    assert match and peak == score
    assert (int(match[1]), word) in winners
    if n == 333:
        assert len(winners) == 1
    print(f"Checked {tested} early residues at N={n}. Maximum {peak}.")


def check_windows532() -> None:
    """Count by shifted sum and first fall, independent of interval subdivision."""
    n = 532
    cutoffs = n + comb(n-1, 2)
    total = 0
    for lo, hi, shift, growth, expected in [
        (2, 7, 1, 1, 1041487),
        (7, 23, 5, 3, 4852216),
        (23, 53, 15, 9, 8716286),
        (53, 107, 34, 20, 13860657),
        (107, 188, 68, 40, 16557879),
        (188, 320, 119, 70, 19604143),
        (320, 999, 202, 119, 19052615),
    ]:
        assert 3**shift <= 2**(shift+growth)
        assert n + growth <= 556 - shift - 23 + lo
        count = 0
        for s in range(2, n-1):
            # Admissible first rises are 1 mod (shift+1), strictly below s.
            mult = 1 + (s-2) // (shift+1)
            for ell in range(1, min(n-s, hi)):
                slack = n - 1 - s - ell
                width = n + min(growth, (3*slack + 4) // 5)
                if width - s < hi:
                    cutoffs += mult
                low, high = max(lo, ell+1), min(hi, width-s)
                count += mult * max(0, high-low)
        assert count == expected, (lo, count)
        total += count
    assert (total, cutoffs) == (83685283, 646639)
    print(f"Seven windows, {total} interior tuples and {cutoffs} cutoffs including prefix.")
    check_prefix(n)


def main(filename: str, dyadic: bool) -> None:
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    listed = {n: set() for n in GRID}
    with (HERE / "maxima.tsv").open() as src:
        rows = csv.reader(src, delimiter="\t")
        next(rows)
        for row in rows:
            n, b, x, *counts = map(int, row)
            assert x % 2 and 0 < x < 2**n and x not in listed[n]
            assert GRID[n] == b and runs(x) == tuple(counts)
            assert len(counts) == 7 and min(counts) > 0 and sum(counts[::2]) == b
            listed[n].add(x)

    # Compare with the existing cycle table after reconstructing the runs.
    previous = HERE.parent / "friends/m-cycle-112/rises.txt"
    compared = set()
    for line in previous.read_text().splitlines():
        if line.startswith("4 "):
            _, n, b, *counts = map(int, line.split())
            if n in GRID:
                assert GRID[n] == b and tuple(counts) in {runs(x) for x in listed[n]}
                compared.add(n)
    assert compared == set(GRID)

    output = Path(filename).read_text().splitlines()
    counts = "dyadic-counts.txt" if dyadic else "counts.txt"
    assert [line for line in output if line.startswith("N=")] == (
        HERE / counts).read_text().splitlines()
    seen = {}
    for line in output:
        if line.startswith("N="):
            t = {k: int(v) for k, v in (item.split("=") for item in line.split())}
            n, b = t["N"], t["max"]
            assert n not in seen and GRID[n] == b
            assert 0 <= t["matches"] <= t["filtered"]
            if dyadic:
                assert (t["entries"], t["edge"], t["joins"]) == sizes(n, b)
                assert t["replayed"] >= t["maximizers"]
            else:
                assert t["entries"] == 1 + comb(b - 1, 2)
                assert t["edge"] == n + comb(n - 1, 2) + comb(n - 1, 3)
                assert t["joins"] == comb(n - 1, 4)
                assert t["replayed"] == t["edge"] + t["matches"]
            assert t["maximizers"] == len(listed[n]) > 0
            seen[n] = set()
        elif (m := re.fullmatch(r"  n=(\d+)", line)):
            x = int(m[1])
            assert x not in seen[n]
            seen[n].add(x)
        elif not re.fullmatch(r"  time=[0-9.e+\-]+s", line):
            raise ValueError(line)
    assert seen == listed
    print(f"Checked all {len(seen)} rows and {sum(map(len, seen.values()))} attaining inputs.")


if __name__ == "__main__":
    if sys.argv[1:] in (["--prefix333"], ["--windows532"], ["--six"], ["--cycles51"]):
        if not __debug__:
            raise SystemExit("Run with assertions enabled.")
        if sys.argv[1] == "--cycles51":
            check_pair843()
            check_seven()
        elif sys.argv[1] == "--six":
            check_six()
        elif sys.argv[1] == "--windows532":
            check_windows532()
        else:
            check_prefix(333)
    elif len(sys.argv) == 2:
        main(sys.argv[1], False)
    elif len(sys.argv) == 3 and sys.argv[1] == "--dyadic":
        main(sys.argv[2], True)
    else:
        raise SystemExit("Usage: python3 audit.py [--prefix333 | --windows532 | --six | --cycles51] "
                         "or audit.py [--dyadic] FILE")
