#!/usr/bin/env python3
"""W09 / direction 1: residue-aware recount of the N13 window deficit.

The baseline is the independent N13 recount in
``experiments/reviews/n13-recount/recount.py``.  This script reimplements its
44-transition window DP and extends each walk with the residue of the current
odd value modulo 2^k.

The extension is exact and compressed.  While p > 0 low bits of the current
value are known, the reachable residues are uniform over the odd classes mod
2^p.  A state is therefore ``(height, cost, p)`` and carries the multiplicity
``q`` of exponent-prefix walks represented by each such residue.  If the next
shortcut exponent is a:

* a < p: exactly the residues with v2(3x+1) = a permit that continuation;
* a >= p: only the unique residue class x = -3^{-1} (mod 2^p) permits it,
  and after dividing by 2^a no tracked low bit remains, so p becomes 0.

These branches exist for every exponent choice, which is why tracking residue
does not remove paths: every finite exponent sequence is realised by exactly
one odd start residue modulo 2^(s+1), where s is the total number of divisions.
The programme reports that invariance rather than assuming it.

All arithmetic that decides a count is integer arithmetic.  Decimal is used
only to display the final log-based constant.
"""

from __future__ import annotations

import argparse
import json
import os
import resource
import sys
import time
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
from typing import Dict, Iterable, Optional, Tuple

getcontext().prec = 80
LN2 = Decimal(2).ln()
LN3 = Decimal(3).ln()

# Constants copied from the N13 text through the independent recount.
A = 1_193_652_440_098
B = 753_110_839_881
P = 217_976_794_617
Q = 137_528_045_312
NWIN = 44
CAP = 70
SCALE = 16
MUP_COEF = 44_247          # section 1: M < 44247 * 2^60
TARGET_COEF = 28_955       # N13 threshold before this work
FRONTIER_COEF = 2_075      # Barina frontier / 2^60
DEFICIT_REVIEW_C = 565_835_263_630
CONSTANT_REVIEW_C = Decimal("28954.38550707892876306471923412923683406936465015827640")
SUCCESS_COEF = 2_075

State = Tuple[int, int]
ResidueState = Tuple[int, int, int]


def intervals() -> list[Tuple[int, int]]:
    cuts = sorted({(-j * P) % Q for j in range(NWIN + 1)} | {Q})
    assert cuts[0] == 0 and cuts[-1] == Q
    return list(zip(cuts[:-1], cuts[1:]))


def transition_cost(H: int, R: int) -> int:
    """floor(16*(1 - 2^-H)/(1 + R/Q)); integer only."""
    if H == 0:
        return 0
    num = SCALE * ((1 << H) - 1) * Q
    den = (1 << H) * (Q + R)
    return num // den


def window_tables(z: int, w: int) -> Tuple[list[int], list[int]]:
    f = [(z + j * P) // Q for j in range(NWIN + 1)]
    for j in range(NWIN + 1):
        assert (w - 1 + j * P) // Q == f[j]
    R = [z + j * P - Q * f[j] + (w - z) for j in range(NWIN + 1)]
    assert all(r <= Q for r in R)
    return f, R


def baseline_window_dp(z: int, w: int) -> Tuple[list[int], dict[State, int], int]:
    """N13's height/cost DP, with tracking switched off."""
    f, R = window_tables(z, w)
    states: dict[State, int] = {(0, 0): 1}
    peak = 1
    for j in range(1, NWIN + 1):
        df = f[j] - f[j - 1]
        nxt: dict[State, int] = defaultdict(int)
        Rj = R[j]
        for (h, c), mult in states.items():
            for H in range(h + df):
                cc = c + transition_cost(H, Rj)
                if cc < CAP:
                    nxt[(H, cc)] += mult
        states = nxt
        peak = max(peak, len(states))
    return f, dict(states), peak


def residue_window_dp(
    z: int, w: int, k: int
) -> Tuple[list[int], dict[ResidueState, int], int]:
    """Residue-aware DP.  k must be >= 1.

    State ``(h, c, p) -> q``.  For p > 0, q is the multiplicity per odd
    residue class modulo 2^p (the distribution is uniform); p = 0 means no
    low bits are tracked.  At the end of the 44-step window q is the number
    of distinct exponent-prefix walks in the state.
    """
    if k < 1:
        raise ValueError("residue tracking needs k >= 1")
    f, R = window_tables(z, w)
    states: dict[ResidueState, int] = {(0, 0, k): 1}
    peak = 1
    for j in range(1, NWIN + 1):
        df = f[j] - f[j - 1]
        nxt: dict[ResidueState, int] = defaultdict(int)
        Rj = R[j]
        for (h, c, p), q in states.items():
            for H in range(h + df):
                a = h + df - H          # exponent a >= 1
                cc = c + transition_cost(H, Rj)
                if cc >= CAP:
                    continue
                if p == 0:
                    nxt[(H, cc, 0)] += q
                elif a < p:
                    # A positive fraction of residues mod 2^p has
                    # v2(3r+1) = a.  Uniformity is preserved and q is
                    # unchanged per surviving residue.
                    nxt[(H, cc, p - a)] += q
                else:
                    # Only r = -3^{-1} mod 2^p can have valuation >= p;
                    # beyond that the later bits are free and precision is 0.
                    nxt[(H, cc, 0)] += q
        states = nxt
        peak = max(peak, len(states))
    return f, dict(states), peak


def contribution(
    f: list[int], states: dict, z: int, w: int, residue_mode: bool
) -> Tuple[int, int, int]:
    """Return (deficit contribution, sum(70-c), retained paths)."""
    total = ones = paths = 0
    for key, mult in states.items():
        if residue_mode:
            H, c, p = key
            if p != 0:
                # Not expected for the 44-step window at k <= 32: every
                # retained path has total exponent s >= 65.  Fail rather than
                # silently use an unvalidated contribution.
                raise AssertionError(f"terminal precision {p} != 0 at k<=32")
        else:
            H, c = key
        s = f[NWIN] - H
        assert s >= NWIN
        # W = 44247*2^60*(1.4(w-z)+10)/Q.  The N13 bound per residue class
        # modulo 2^(s+1) is 1 + floor(W/2^(s+1)).
        Wnum = MUP_COEF * (1 << 60) * (14 * (w - z) + 100)
        Wden = 10 * Q * (1 << (s + 1))
        per_path = 1 + Wnum // Wden
        total += mult * (CAP - c) * per_path
        ones += mult * (CAP - c)
        paths += mult
    return total, ones, paths


def run_recount(k: Optional[int]) -> dict:
    """Run baseline (k=None) or residue tracking (k>=1)."""
    started = time.perf_counter()
    residue_mode = k is not None
    total = ones = paths = 0
    state_visits = 0
    peak_states = 0
    per_interval = []
    all_state_histograms_match = True
    for z, w in intervals():
        f_base, baseline_states, baseline_peak = baseline_window_dp(z, w)
        if residue_mode:
            f, states, peak = residue_window_dp(z, w, k)
            residue_hist: dict[State, int] = defaultdict(int)
            for state, mult in states.items():
                H, c, p = state
                if p != 0:
                    raise AssertionError(
                        f"terminal precision {p} != 0 at k={k}; "
                        "the 44-step cheap window should have exhausted the bits"
                    )
                residue_hist[(H, c)] += mult
            if dict(residue_hist) != baseline_states:
                all_state_histograms_match = False
        else:
            f, states, peak = f_base, baseline_states, baseline_peak
        sub, sub_ones, sub_paths = contribution(f, states, z, w, residue_mode)
        total += sub
        ones += sub_ones
        paths += sub_paths
        state_visits += len(states)
        peak_states = max(peak_states, peak, baseline_peak)
        per_interval.append(sub)

    elapsed = time.perf_counter() - started
    peak_rss_kb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return {
        "tracking": "on" if residue_mode else "off",
        "k": k if residue_mode else 0,
        "deficit": total,
        "ones_part": ones,
        "w_part": total - ones,
        "retained_paths": paths,
        "intervals": len(per_interval),
        "per_interval_deficit": per_interval,
        "terminal_state_visits": state_visits,
        "peak_dp_states_per_interval": peak_states,
        "all_terminal_state_histograms_match_baseline": all_state_histograms_match,
        "elapsed_seconds": elapsed,
        "peak_rss_kb": peak_rss_kb,
        "python_version": sys.version.split()[0],
    }


def final_constant(deficit: int) -> dict:
    """N13 section 2/3 arithmetic with exact rational U and Decimal logs."""
    Ufr = Fraction(CAP * Q - deficit, (4 * CAP + SCALE * NWIN) * Q)
    U = Decimal(Ufr.numerator) / Decimal(Ufr.denominator)
    delta = Decimal(P) * LN2 - Decimal(Q) * LN3
    mean_bd = (1 / (1 - 12 * delta)) * (
        Decimal(1) / (2 * LN2) + Decimal(1) / Q - U
    )
    c = Decimal(Q) / (3 * delta) * mean_bd / (Decimal(2) ** 60)
    return {
        "U_lower_bound": str(U),
        "delta": str(delta),
        "c": c,
        "M_upper_over_2^60": c,
        "below_target_28955": c < TARGET_COEF,
        "below_4000": c < 4000,
        "below_success_2075": c < SUCCESS_COEF,
    }


def zero_deficit_floor() -> Decimal:
    """Absolute floor of this N13 inequality when the deficit is zero."""
    delta = Decimal(P) * LN2 - Decimal(Q) * LN3
    U = Decimal(CAP) / Decimal(4 * CAP + SCALE * NWIN)
    mean_bd = (1 / (1 - 12 * delta)) * (
        Decimal(1) / (2 * LN2) + Decimal(1) / Q - U
    )
    return Decimal(Q) / (3 * delta) * mean_bd / (Decimal(2) ** 60)


def main(argv: Optional[list[str]] = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--k", type=int, default=0,
                    help="0 = tracking off/baseline; k>=1 = track residues mod 2^k")
    ap.add_argument("--json", type=Path, default=None,
                    help="write the full result and metrics to this JSON file")
    ap.add_argument("--compare", action="store_true",
                    help="compare against the published review integer deficit")
    args = ap.parse_args(argv)
    if args.k < 0:
        ap.error("k must be >= 0")
    k = None if args.k == 0 else args.k
    result = run_recount(k)
    const = final_constant(result["deficit"])
    result.update({
        "U_lower_bound": const["U_lower_bound"],
        "delta": const["delta"],
        "c": str(const["c"]),
        "below_target_28955": const["below_target_28955"],
        "below_4000": const["below_4000"],
        "below_success_2075": const["below_success_2075"],
        "zero_deficit_floor": str(zero_deficit_floor()),
        "review_deficit": DEFICIT_REVIEW_C,
        "review_deficit_match": result["deficit"] == DEFICIT_REVIEW_C,
        "review_constant": str(CONSTANT_REVIEW_C),
    })

    label = "off (baseline)" if k is None else f"on, k={k}"
    print(f"N13 window-deficit recount: residue tracking {label}")
    print(f"intervals: {result['intervals']}")
    print(f"retained paths: {result['retained_paths']}")
    print(f"sum (70-c) over paths: {result['ones_part']}")
    print(f"W part: {result['w_part']}")
    print(f"DEFICIT: {result['deficit']}")
    print(f"matches published 565835263630: {result['review_deficit_match']}")
    print(f"U lower bound: {result['U_lower_bound']}")
    print(f"c in M < c*2^60: {result['c']}")
    print(f"c < 28955: {result['below_target_28955']}")
    print(f"c < 4000: {result['below_4000']}")
    print(f"c <= 2075: {result['below_success_2075']}")
    print(f"zero-deficit floor of this inequality: {result['zero_deficit_floor']}")
    print(f"terminal-state visits: {result['terminal_state_visits']}")
    print(f"terminal (H,cost) histogram matches baseline on all intervals: "
          f"{result['all_terminal_state_histograms_match_baseline']}")
    print(f"peak DP states in one interval: {result['peak_dp_states_per_interval']}")
    print(f"elapsed_seconds: {result['elapsed_seconds']:.6f}")
    print(f"peak_rss_kb: {result['peak_rss_kb']}")

    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")

    if args.compare and not result["review_deficit_match"]:
        print("ERROR: baseline deficit differs from the independently reviewed value",
              file=sys.stderr)
        return 1
    if not result["all_terminal_state_histograms_match_baseline"]:
        print("ERROR: residue tracking changed a terminal state histogram",
              file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
