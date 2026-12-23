"""Exact checks for UniformLoss, LinearRecords and the signed count identity."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parent
ages = run_path(str(root/"check_longer_ages.py"))
records = run_path(str(root/"check_minimum_records.py"))
H, step = ages["H"], ages["step"]
trajectory, recut, record = (records[k] for k in ("trajectory", "recut", "record"))


@lru_cache(maxsize=None)
def threshold(b):
    k = max(k for k in range(b+1) if 3**k <= 1 << b)
    assert 3**k <= 1 << b < 3**(k+1)
    return F(comb(b, k), 1 << b)


def loss_checks(stats):
    examples = []
    for j in range(1, 11):
        present, partners = ages["direct"](j, False, Counter())
        # No earlier eligibility can use an octave beyond this enumeration.
        for r in range(1, j+1):
            cap = 3**r + F(3, 2)**r-1
            assert cap < 2 << H(j, False)
        for label, pop in enumerate((present, partners)):
            total = sum(F(1, x) for x in pop)
            active = []
            for x, (times, age, gone) in pop.items():
                b = x.bit_length()-1
                cap = b//b.bit_length()
                extra = min(cap, max(0, H(j, False)-b))
                xs, ks = trajectory(x, max(times[-1], b+extra))
                assert ks[b]+age == j
                assert times[-1] >= b and min(xs[:times[-1]+1]) >= x
                for l in range(1, extra+1):
                    n = b+l
                    assert 1 << n <= 3**j
                    assert n <= times[-1] or ks[n] >= j+1
                    assert xs[n] >= x
                    if n > times[-1]:
                        stats["past odd site"] += 1
                    stats["endpoints"] += 1
                if not gone:
                    continue
                for p in (0, 1, 4):
                    rational = total*(1+b)**p*(1 << (extra//25)) < threshold(b)
                    k = max(h for h in range(b+1) if 3**h <= 1 << b)
                    integer = (total.numerator*(1+b)**p << (b+extra//25)
                               < total.denominator*comb(b, k))
                    assert rational == integer
                    stats["cutoffs"] += 1
                    if integer and age >= j.bit_length():
                        active.append((x, p))
            if active:
                examples.append((label, j, active))
                assert F(311026, 10**6) < total < F(311027, 10**6)
                assert threshold(4) == F(3, 8)
    expected = [(1, 9, [(x, 0) for x in (31, 47, 63, 71, 91, 103)])]
    assert examples == expected and trajectory(27, 3)[0][-1] == 31
    print("Accepted departures through depth 10", examples)


def cut_checks(stats):
    # The small slope and horizon exercise the actual algebra of the cut.
    # q = 3/5 has 2^(1/q-alpha) = cubert(32)/3 > 19/18,
    # so C_q < 6. Use w > 12 as the large case.
    assert 32*6**3 > 19**3
    for b in range(2, 14):
        horizon = 4*b
        dates = (horizon, horizon+11)
        groups = {}
        totals = [defaultdict(F), defaultdict(F)]
        raw = [defaultdict(F), defaultdict(F)]
        for x in range(1 << b, 2 << b):
            ys, ks = trajectory(x, dates[-1])
            l = recut(ys, ks, 0, horizon, 3, 5)
            k, w = ks[l], ys[l]
            weight = F(1, x)
            if w > 12:
                assert 2**l*(w-6) < 3**k*x <= 2**l*w
                assert min(ys[:l+1]) == w and ys.index(w) == l
                # At rational slope, every suffix up to the cut is tested.
                assert all(3*(l-t) >= 5*(k-ks[t]) for t in range(l+1))
                stats["large cuts"] += 1
                if l:
                    stats["strict cuts"] += 1
            else:
                stats["bounded cuts"] += 1
            for i, N in enumerate(dates):
                full = record(ys, ks, 0, N)
                raw[i][full] += weight
                if w > 12:
                    z, d, h = record(ys, ks, l, N)
                    assert (z, d+l, h+k) == full
                    stats["full records"] += 1
                    key = (i, w, l, k)
                    if key in groups:
                        assert groups[key] == full
                        stats["merged"] += 1
                    groups[key] = full
                    totals[i][key] += weight
                else:
                    assert full[0] <= 12
                    totals[i]["small", full] += weight
        for i in range(2):
            rebuilt = defaultdict(F)
            for key, mass in totals[i].items():
                restored = key[1] if key[0] == "small" else groups[key]
                if key[0] != "small":
                    assert mass*key[1] < 32
                rebuilt[restored] += mass
            assert rebuilt == raw[i]


def signed_checks(stats):
    for t in range(3, 15):
        for x in range(1, (1 << t)+1):
            ys, ks = trajectory(x, t)
            value = ys[t-2] % 4
            sign = (value == 3)-(value == 0)
            assert sign == ks[t]-ks[t-2]-1
            stats["residue signs"] += 1


if __name__ == "__main__":
    s = Counter()
    loss_checks(s)
    cut_checks(s)
    signed_checks(s)
    assert all(s[k] for k in ("past odd site", "bounded cuts", "strict cuts", "merged"))
    print("Uniform rows", dict(s))
