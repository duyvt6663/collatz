"""Calibration: replay the kill test on the tests behind routes the agents dropped.

Each KILLED case is a finite stand-in for the test a Collatz route relied on before a
fake model was found to pass it (13-19 Dec 2026; the 11 self-dropped routes whose
obstruction was "a synthetic, random or other-rule model also passes"). Each SURVIVED
case is a test that kept standing after review. The stand-ins were written from the map
items' text; they are not the original asymptotic statements, only their finite shape.

    python3 -I -B tools/kill_test.py history [--seed N] [--json]
"""
from __future__ import annotations

import cmath
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import kill_test as kt  # noqa: E402

LOG3 = kt.LOG3
TERRAS_BITS = 8
_TERRAS = {}
for _r in range(1 << TERRAS_BITS):
    _TERRAS[tuple(kt.run_map(_r, TERRAS_BITS)[1])] = _r


def corrections(s):
    """e_t = 2 x_{t+1} - 3^{p_t} x_t (1 on every real odd step, 0 on every real even step)."""
    v, p = s.values, s.parity
    return [2 * v[t + 1] - (3 * v[t] if p[t] else v[t]) for t in range(s.n)]


# ---------------------------------------------------------------- killed routes

def r06_incoming_residues(s):
    """lead T219-T221: local histories supply enough incoming residues. Share of the 128 odd
    residues mod 256 read off the next 8 parity steps at odd visits."""
    seen = set()
    for t in s.odd_times:
        if t + TERRAS_BITS <= s.n:
            seen.add(_TERRAS[tuple(s.parity[t:t + TERRAS_BITS])])
    return len(seen) / 128


def r11_affine_congruences(s, block=25, modulus=3 * 5 * 7 * 11 * 13 * 17 * 19 * 23):
    """solver-2 T87-T88: endpoint and modular tests. On every block between endpoints x, z the
    affine numerator A x + C - D z vanishes modulo a prescribed odd M."""
    for i in range(0, s.n - block + 1, block):
        A, C, D = kt.affine(s.parity[i:i + block], s.a, s.k)
        num = Fraction(A * s.values[i] + C - D * s.values[i + block])
        if (num.numerator * pow(num.denominator, -1, modulus)) % modulus:
            return False
    return True


def r17_near_cancellations(s, window=8):
    """solver-2 T191-T193: counting threshold of near cancellations. Share of pairs of length-8
    windows whose height changes agree to 1e-6."""
    L = s.logs
    deltas = [round((L[t + window] - L[t]) * 1e6) for t in range(s.n - window)]
    pairs = sum(c * (c - 1) // 2 for c in Counter(deltas).values())
    total = len(deltas) * (len(deltas) - 1) // 2
    return pairs / total


def r18_rotation_signal(s):
    """solver-2 T194-T198: the Fourier rotation signal. Heights must follow the rotation
    t -> log2 x_0 + Q_t log2 3 - t closely: amplitude of the phase error at frequency 1."""
    L, q, acc = s.logs, 0, 0
    for t in range(s.n + 1):
        acc += cmath.exp(2j * math.pi * (L[t] - (L[0] + q * LOG3 - t)))
        if t < s.n:
            q += s.parity[t]
    return abs(acc) / (s.n + 1) >= 0.99


def r19_one_sided_energy(s):
    """solver-2 T199: one-sided rotation-energy test. Every step's correction to the pure
    rotation is on the positive side, and their total is tiny relative to the heights."""
    e = corrections(s)
    if any(c < 0 for c in e):
        return False
    rel = sum(float(Fraction(c) / Fraction(s.values[t])) for t, c in enumerate(e) if c)
    return rel < 1e-6


def r22_calendar_spacing(s):
    """solver-2 T237-T242: travel and spacing inequalities on the calendar of odd steps.
    Longest gap between odd steps."""
    longest = run = 0
    for p in s.parity:
        run = 0 if p else run + 1
        longest = max(longest, run)
    return longest


def r24_drift_sign(s):
    """solver-3 T49: waiting-fraction sign and decrease. The stretch decreases on average and
    its odd-step density is below 1/log2 3."""
    return s.logs[-1] < s.logs[0] and s.odd / s.n < 1 / LOG3


def r29_popular_sums(s):
    """solver-3 T127-T140: popular sums. Normalised additive energy of the set of odd times."""
    times = s.odd_times
    sums = Counter(a + b for a in times for b in times)
    return sum(c * c for c in sums.values()) / len(times) ** 3


def r31_endpoint_repeats(s, window=32):
    """solver-3 T159-T168: endpoint constraints and repeated displacements. Share of windows
    whose odd count (read from the endpoints only) equals the most common one."""
    counts, q = [], 0
    pref = [0]
    for p in s.parity:
        q += p
        pref.append(q)
    counts = [pref[t + window] - pref[t] for t in range(s.n - window + 1)]
    return Counter(counts).most_common(1)[0][1] / len(counts)


def r32_phase_tests(s, dims=4):
    """solver-3 T169-T174: fixed-dimensional phase tests. Largest low-frequency Weyl sum of the
    fractional heights."""
    L = s.logs
    return max(abs(sum(cmath.exp(2j * math.pi * h * x) for x in L)) / len(L) for h in range(1, dims + 1))


def r46_timing_bound(s):
    """solver-4 T131-T140: timing bound on visits. Longest wait between successive new record
    lows of the height."""
    best, last, longest = math.inf, 0, 0
    for t, h in enumerate(s.logs):
        if h < best:
            best, longest, last = h, max(longest, t - last), t
    return max(longest, len(s.logs) - 1 - last)


# ---------------------------------------------------------------- survived review

def s1_cycle_equation(c):
    """Cycle equation (Boehm-Sontacchi; used by the refereed m-cycle certificate and N345's
    79-bit test): the parity word's 3n+1 fixed point C/(2^P - 3^K) is a positive integer and
    is the cycle's first value."""
    A, C, D = kt.affine(c.parity)
    if D <= A or C % (D - A):
        return False
    return C // (D - A) == c.values[0]


def s2_one_sided_integer_path(s):
    """Refereed sign-dependent step (review-N167 claim 2, review-N169 claim 6): on an exact
    positive integer 3n+1 path every later state is at least its multiplier times x_0."""
    v = s.values
    if not all(isinstance(x, int) and x > 0 for x in v):
        return False
    q = 0
    for t in range(s.n):
        x = v[t]
        nxt = (3 * x + 1) // 2 if x % 2 else x // 2
        if v[t + 1] != nxt or s.parity[t] != x % 2:
            return False
        q += s.parity[t]
        if v[t + 1] * 2 ** (t + 1) < v[0] * 3 ** q:
            return False
    return True


def s3_terras_decoding(s, bits=64):
    """2-adic decoding (Terras 1976; the project's 2-adic pilots and N2322's decoding): the
    first 64 parity steps determine x_0 mod 2^64, and x_0 is that residue."""
    if not isinstance(s.values[0], int):
        return False
    word = s.parity[:bits]
    r = 0
    for j in range(len(word)):
        for cand in (r, r + (1 << j)):
            if kt.run_map(cand, j + 1)[1] == word[:j + 1]:
                r = cand
                break
        else:
            return False
    return s.values[0] % (1 << len(word)) == r


KILLED = [
    # key, agent and rounds, what killed it (map item), test, adversary family that matches the historical kill
    ("R06", "lead T219-T221", "free unobserved transitions already give enough residues", r06_incoming_residues, ("synthetic", "broken-link")),
    ("R11", "solver-2 T87-T88", "N756: a formal middle meets all endpoint and modular tests", r11_affine_congruences, ("shuffled", "synthetic", "rearranged", "rational")),
    ("R17", "solver-2 T191-T193", "artificial fragments with broken joins keep the near cancellations", r17_near_cancellations, ("broken-link",)),
    ("R18", "solver-2 T194-T198", "fragments with sparse broken connections keep the rotation signal", r18_rotation_signal, ("broken-link",)),
    ("R19", "solver-2 T199", "N1502: genuine stretches with 24 broken joins pass the one-sided test", r19_one_sided_energy, ("broken-link",)),
    ("R22", "solver-2 T237-T242", "N1912: shuffled calendars satisfy the spacing inequalities", r22_calendar_spacing, ("shuffled", "rearranged")),
    ("R24", "solver-3 T49", "N676: one changed arrow (31 a fixed point) keeps sign and decrease", r24_drift_sign, ("mirror", "other-rule")),
    ("R29", "solver-3 T127-T140", "an artificial model meets the restrictions with popular sums", r29_popular_sums, ("synthetic",)),
    ("R31", "solver-3 T159-T168", "N1217: endpoint constraints allow repeated displacements", r31_endpoint_repeats, ("broken-link", "rearranged", "shuffled")),
    ("R32", "solver-3 T169-T174", "N1631: a concentrated model survives fixed-dimensional phase tests", r32_phase_tests, ("synthetic",)),
    ("R46", "solver-4 T131-T140", "N2053: rearranged rows satisfy the timing bound", r46_timing_bound, ("rearranged",)),
]

SURVIVED = [
    ("S1", "cycle", "cycle equation: integer fixed point of the parity word", s1_cycle_equation),
    ("S2", "trajectory", "one-sided bound on an exact positive integer path", s2_one_sided_integer_path),
    ("S3", "trajectory", "2-adic decoding of the start from its parity steps", s3_terras_decoding),
]

# The lead's three-probe check on 19 Dec (N2316, N2322, N2328): best case vs remaining gap.
GAIN_CASES = [("lead T255, 19 Dec", 0.01743, 9.3e-11)]


def run(samples=16, length=600, seed=1):
    t0 = time.perf_counter()
    traj = kt.trajectory_samples(samples, length, 256, seed)
    cyc = kt.cycle_samples(samples, seed)
    gen = time.perf_counter() - t0
    killed = []
    for key, who, why, test, expected in KILLED:
        r = kt.evaluate(test, traj, "trajectory", name=test.__name__)
        killed.append({"key": key, "route": who, "killed_by": why, "flagged": r["flagged"],
                       "hit": bool(r["flagged"]), "matches_history": bool(set(expected) & set(r["flagged"])),
                       "expected": list(expected), "real_pass": f"{r['real']['passed']}/{r['real']['total']}",
                       "seconds": r["seconds"]})
    survived = []
    for key, on, what, test in SURVIVED:
        r = kt.evaluate(test, cyc if on == "cycle" else traj, on, name=test.__name__)
        survived.append({"key": key, "on": on, "test": what, "flagged": r["flagged"],
                         "real_pass": f"{r['real']['passed']}/{r['real']['total']}", "seconds": r["seconds"]})
    gains = [dict(case=c, **kt.max_gain(gap, gain)) for c, gap, gain in GAIN_CASES]
    return {"killed": killed, "survived": survived, "gains": gains, "generate_seconds": round(gen, 3),
            "total_seconds": round(time.perf_counter() - t0, 3)}


def main(argv=None):
    argv = list(argv or [])
    seed = int(argv[argv.index("--seed") + 1]) if "--seed" in argv else 1
    out = run(seed=seed)
    if "--json" in argv:
        print(json.dumps(out, indent=2))
        return 0
    k = out["killed"]
    print(f"killed routes flagged: {sum(r['hit'] for r in k)}/{len(k)} "
          f"(by the same kind of fake that killed them: {sum(r['matches_history'] for r in k)}/{len(k)})")
    for r in k:
        mark = "hit " if r["hit"] else "MISS"
        same = "same fake" if r["matches_history"] else "other fake"
        print(f"  {mark} {r['key']} {r['route']:<19} real {r['real_pass']:<6} {same:<10} flagged: {', '.join(r['flagged']) or '-'}")
    s = out["survived"]
    print(f"tests that survived review left alone: {sum(not r['flagged'] for r in s)}/{len(s)}")
    for r in s:
        print(f"  {'ok  ' if not r['flagged'] else 'FLAG'} {r['key']} {r['test']} ({r['on']}, real {r['real_pass']})"
              + (f" flagged: {', '.join(r['flagged'])}" if r["flagged"] else ""))
    for g in out["gains"]:
        print(f"max gain, {g['case']}: {g['best_gain']:.3g} against {g['gap']:.6g} -> {g['verdict']} "
              f"({g['share_of_gap']:.3g} of the gap)")
    print(f"{out['total_seconds']} s in all ({out['generate_seconds']} s building the samples)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
