#!/usr/bin/env python3
"""Independent checks of the CNF encoding.

1. Exhaustive truth-table check of the 3-input XOR and carry gates.
2. Exhaustive check of the odd-branch arithmetic q=(3*x+c)/2 for odd x.
3. End-to-end comparison, at a chosen bit width b, between the SAT encoder's
   exact-(L,K) enumeration and an independent exhaustive functional-graph
   search (exhaustive_check.all_cycles) for every L<=Lmax and every feasible K.
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from collections import defaultdict
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

from exhaustive_check import all_cycles
from sat_cycles import (
    EncType,
    _add3,
    _add_xor3,
    _build_odd_quotient,
    enumerate_cycles,
    new_var,
)
from pysat.formula import CNF
from pysat.solvers import Solver


def solve_model(cnf: CNF, assumptions: Sequence[int] | None = None) -> set[int] | None:
    with Solver(name="cd195", bootstrap_with=cnf.clauses) as solver:
        sat = solver.solve(assumptions=list(assumptions or []))
        if not sat:
            return None
        return {lit for lit in solver.get_model() if lit > 0}


def test_gates() -> Dict[str, int]:
    n_xor = 0
    for mask in range(8):
        vals = [(mask >> k) & 1 for k in range(3)]
        cnf = CNF()
        ins = [new_var(cnf) for _ in range(3)]
        out = _add_xor3(cnf, *ins)
        model = solve_model(cnf, [v if x else -v for v, x in zip(ins, vals)])
        assert model is not None
        got = int(out in model)
        assert got == (sum(vals) & 1), (vals, got)
        n_xor += 1

    n_add = 0
    for mask in range(8):
        vals = [(mask >> k) & 1 for k in range(3)]
        cnf = CNF()
        ins = [new_var(cnf) for _ in range(3)]
        s, carry = _add3(cnf, *ins)
        model = solve_model(cnf, [v if x else -v for v, x in zip(ins, vals)])
        assert model is not None
        total = sum(vals)
        assert int(s in model) == (total & 1), (vals, "sum")
        assert int(carry in model) == (total >= 2), (vals, "carry")
        n_add += 1
    return {"xor3_cases": n_xor, "add3_cases": n_add}


def test_odd_quotient(max_b: int) -> Dict[str, int]:
    cases = 0
    for c in (1, 5):
        for b in range(1, max_b + 1):
            for xval in range(1, 1 << b, 2):
                cnf = CNF()
                true_var = new_var(cnf)
                false_var = new_var(cnf)
                cnf.append([true_var])
                cnf.append([-false_var])
                x = [true_var] + [new_var(cnf) for _ in range(b - 1)]
                for j in range(1, b):
                    cnf.append([x[j] if ((xval >> j) & 1) else -x[j]])
                q = _build_odd_quotient(cnf, c, x, b, true_var, false_var, b + 2)
                model = solve_model(cnf)
                assert model is not None, (c, b, xval)
                got = sum((v in model) << j for j, v in enumerate(q))
                expected = (3 * xval + c) // 2
                assert got == expected, (c, b, xval, got, expected)
                cases += 1
    return {"odd_quotient_cases": cases}


def feasible_ks(L: int) -> List[int]:
    return [K for K in range(1, L + 1) if (1 << L) > 3 ** K]


def expected_by_lk(c: int, b: int, Lmax: int) -> Dict[Tuple[int, int], set[Tuple[int, ...]]]:
    expected: Dict[Tuple[int, int], set[Tuple[int, ...]]] = defaultdict(set)
    for cyc in all_cycles(c, b):
        L = len(cyc)
        if L <= Lmax:
            K = sum(n & 1 for n in cyc)
            expected[(L, K)].add(tuple(cyc))
    return expected


def test_end_to_end(c: int, b: int, Lmax: int, solver_name: str = "cd195") -> Dict[str, object]:
    expected = expected_by_lk(c, b, Lmax)
    mismatches: List[Dict[str, object]] = []
    checked = 0
    sat_expected = 0
    t0 = time.perf_counter()
    for L in range(1, Lmax + 1):
        for K in feasible_ks(L):
            checked += 1
            res = enumerate_cycles(c, b, L, K, solver_name=solver_name, card_encoding=EncType.seqcounter)
            actual = {tuple(cyc) for cyc in res["cycles"]}
            exp = expected.get((L, K), set())
            if exp:
                sat_expected += 1
            if actual != exp:
                mismatches.append({
                    "L": L, "K": K, "expected": sorted(exp), "actual": sorted(actual),
                    "status": res["status"],
                })
    elapsed = time.perf_counter() - t0
    return {
        "c": c, "b": b, "Lmax": Lmax,
        "instances_checked": checked,
        "instances_with_expected_cycles": sat_expected,
        "n_expected_cycles": sum(len(v) for v in expected.values()),
        "n_mismatches": len(mismatches),
        "mismatches": mismatches,
        "elapsed_s": elapsed,
    }


def main(argv: Sequence[str] | None = None) -> int:
    p = argparse.ArgumentParser()
    p.add_argument("--max-b-gate", type=int, default=9)
    p.add_argument("--b-e2e", type=int, default=16)
    p.add_argument("--Lmax", type=int, default=30)
    p.add_argument("--out-json", default=None)
    args = p.parse_args(argv)

    report = {}
    report["gates"] = test_gates()
    report["odd_quotient"] = test_odd_quotient(args.max_b_gate)
    e2e = []
    for c in (1, 5):
        e2e.append(test_end_to_end(c, args.b_e2e, args.Lmax))
    report["end_to_end"] = e2e
    report["all_passed"] = all(x["n_mismatches"] == 0 for x in e2e)
    text = json.dumps(report, indent=2, sort_keys=True)
    print(text)
    if args.out_json:
        Path(args.out_json).write_text(text + "\n")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
