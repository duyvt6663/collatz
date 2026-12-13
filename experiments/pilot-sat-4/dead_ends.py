#!/usr/bin/env python3
"""Reproduce the dead-end comparisons reported in RESULT.md.

Two variants of a symbolic stopping certificate are compared for every
residue class at every k=1..16:

1. full any-prefix test: at every t=1..k stop if the affine image is below n
   for all n>=2 in the class (the method used by the experiment);
2. final-prefix-only test: only inspect t=k.

It also counts symbolic steps at which the coefficient-only condition
a<d (or a==d and b<0) holds but the exact inequality at n_min fails.  That
shows why the constant term and the smallest class member are needed.
"""

from __future__ import annotations

import json
import platform
import sys
from datetime import datetime, timezone


def trace(r: int, k: int):
    modulus = 1 << k
    n_rep = modulus if r == 0 else r
    n_min = modulus if r == 0 else (modulus + 1 if r == 1 else r)
    a, b, d = 1, 0, 1
    states = []
    for t in range(1, k + 1):
        p = ((a * n_rep + b) // d) & 1
        if p == 0:
            d *= 2
        else:
            a *= 3
            b = 3 * b + d
        states.append((t, a, b, d))
    return n_min, states


def full_condition(state, n_min: int) -> bool:
    _t, a, b, d = state
    return (a < d or (a == d and b < 0)) and a * n_min + b < d * n_min


def coefficient_condition(state) -> bool:
    _t, a, b, d = state
    return a < d or (a == d and b < 0)


def main() -> int:
    rows = []
    for k in range(1, 17):
        modulus = 1 << k
        any_prefix = 0
        final_only = 0
        coefficient_steps = 0
        coefficient_failed_n_min = 0
        for r in range(modulus):
            n_min, states = trace(r, k)
            if any(full_condition(state, n_min) for state in states):
                any_prefix += 1
            if full_condition(states[-1], n_min):
                final_only += 1
            for state in states:
                if coefficient_condition(state):
                    coefficient_steps += 1
                    if not full_condition(state, n_min):
                        coefficient_failed_n_min += 1
        rows.append(
            {
                "k": k,
                "modulus": modulus,
                "any_prefix_certified": any_prefix,
                "final_prefix_only_certified": final_only,
                "lost_by_checking_final_prefix_only": any_prefix - final_only,
                "coefficient_condition_steps": coefficient_steps,
                "coefficient_condition_failed_at_n_min": coefficient_failed_n_min,
            }
        )

    document = {
        "experiment": "pilot-sat-4",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "python": platform.python_version(),
        "command": " ".join([sys.executable] + sys.argv),
        "description": (
            "dead-end comparisons for the stopping-time certificate generator"
        ),
        "rows_by_k": rows,
        "headline_k16": rows[-1],
    }
    out = "out/pilot-sat-4/dead_ends.json"
    with open(out, "w", encoding="utf-8") as fh:
        json.dump(document, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print(json.dumps(rows[-1], indent=2))
    print(f"wrote {out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
