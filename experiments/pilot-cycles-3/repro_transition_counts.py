#!/usr/bin/env python3
"""Reproduce the finite-count numbers quoted in RESULT.md."""
from __future__ import annotations

import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import audit_n13 as audit  # noqa: E402
import test_transition_count as tally  # noqa: E402


def main() -> None:
    cuts = sorted({(-j * audit.P) % audit.Q for j in range(audit.TRANSITIONS + 1)})
    cuts.append(audit.Q)
    total_paths = 0
    total_states = 0
    observed_max_total = 0
    observed_max_single = 0
    for left, right in zip(cuts, cuts[1:]):
        dp, _, _ = tally.dp_counts(left, right, 5, audit.BUDGET)
        direct, max_total, max_single = tally.direct_counts(
            left, right, 5, audit.BUDGET
        )
        assert dp == direct
        total_paths += sum(dp.values())
        total_states += len(dp)
        observed_max_total = max(observed_max_total, max_total)
        observed_max_single = max(observed_max_single, max_single)

    # Count all 44-transition paths that survive the cost<70 filter.  This
    # demonstrates why direct enumeration of the full deficit is impractical.
    total_44_paths = 0
    for left, right in zip(cuts, cuts[1:]):
        fs = [(left + j * audit.P) // audit.Q for j in range(audit.TRANSITIONS + 1)]
        Rs = [right + j * audit.P - audit.Q * fs[j] for j in range(audit.TRANSITIONS + 1)]
        dp = {(0, 0): 1}
        for j in range(1, audit.TRANSITIONS + 1):
            nxt = {}
            delta_f = fs[j] - fs[j - 1]
            for (height, cost), mult in dp.items():
                for H in range(height + delta_f):
                    new_cost = cost + audit.transition_cost(H, Rs[j])
                    if new_cost < audit.BUDGET:
                        nxt[(H, new_cost)] = nxt.get((H, new_cost), 0) + mult
            dp = nxt
        total_44_paths += sum(dp.values())

    forward_deficit, forward_rows = audit.full_deficit()
    backward_deficit, backward_rows = audit.full_deficit_backward()
    assert backward_rows == [r["deficit_contribution"] for r in forward_rows]

    print(f"phase intervals: {len(cuts) - 1}")
    print(f"5-transition height sequences (before merging): {total_paths}")
    print(f"distinct (H,cost) DP states over all intervals: {total_states}")
    print(f"maximum total exponent f5-H: {observed_max_total}")
    print(f"maximum single exponent: {observed_max_single}")
    print(f"44-transition paths with cost < 70 (forward multiplicity): {total_44_paths}")
    print(f"44-transition deficit, forward DP: {forward_deficit}")
    print(f"44-transition deficit, backward DP: {backward_deficit}")
    print(f"per-interval forward/backward rows match: {backward_rows == [r['deficit_contribution'] for r in forward_rows]}")


if __name__ == "__main__":
    main()
