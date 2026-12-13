#!/usr/bin/env python3
"""CNF encoding and solver for bounded cycles of shortcut Collatz maps.

Map (3x+c)/2 for odd x and x/2 for even x, with c=1 or c=5.

For fixed bit width b and period L, we introduce L b-bit states n_i.  The
parity of n_i is exactly its least-significant bit.  The transition

    n_{i+1} = n_i / 2             if n_i even
    n_{i+1} = (3 n_i + c) / 2     if n_i odd

is encoded as a Boolean circuit.  The odd branch is computed for
x = (1, n_i[1], ..., n_i[b-1]) (i.e. the least significant bit forced to 1),
and a mux selects it only when n_i[0] is true.  A sequential-counter
cardinality constraint requires exactly K odd states.  The index L wraps to 0.

The output is SAT iff there is a positive cycle of the shortcut map with
exact period L, all of whose elements are < 2^b, with exactly K odd steps
over one L-step traversal.

This is a finite search.  UNSAT for an instance is not a statement about
unbounded Collatz.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from dataclasses import asdict, dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    from pysat.card import CardEnc, EncType
    from pysat.formula import CNF
    from pysat.solvers import Solver
except ImportError as exc:  # pragma: no cover - exercised by the user, not tests
    print("ERROR: python-sat is required (python3 -m pip install python-sat)", file=sys.stderr)
    raise


DEFAULT_SOLVER = "cd195"


@dataclass
class InstanceResult:
    c: int
    b: int
    L: int
    K: int
    status: str  # "SAT", "UNSAT", or "SKIPPED"
    n_vars: int
    n_clauses: int
    build_s: Optional[float]
    solve_s: Optional[float]
    total_s: Optional[float]
    solver: str
    cycle: Optional[List[int]] = None
    parity_count: Optional[int] = None
    canonical_cycle: Optional[List[int]] = None
    note: str = ""


def new_var(cnf: CNF) -> int:
    """CNF in python-sat does not expose a new_var method; bump its counter."""
    cnf.nv += 1
    return cnf.nv


def _add_blocking_clause_for_xor4(cnf: CNF, inputs: Sequence[int], out: int) -> None:
    """Add one clause for each input assignment, blocking the wrong out value."""
    for mask in range(16):
        vals = [(mask >> k) & 1 for k in range(4)]
        expected = sum(vals) & 1
        for out_val in (0, 1):
            if out_val == expected:
                continue
            lits = []
            for var, val in zip(inputs, vals):
                lits.append(-var if val else var)
            lits.append(-out if out_val else out)
            cnf.append(lits)


def _add_xor3(cnf: CNF, a: int, b: int, c: int) -> int:
    """Return s with s <-> a xor b xor c."""
    s = new_var(cnf)
    inputs = (a, b, c)
    for mask in range(8):
        vals = [(mask >> k) & 1 for k in range(3)]
        expected = sum(vals) & 1
        for out_val in (0, 1):
            if out_val == expected:
                continue
            lits = []
            for var, val in zip(inputs, vals):
                lits.append(-var if val else var)
            lits.append(-s if out_val else s)
            cnf.append(lits)
    return s


def _add_threshold2_of3(cnf: CNF, a: int, b: int, c: int) -> int:
    """Return e with e <-> at least two of a,b,c are true."""
    e = new_var(cnf)
    # e -> at least two true: every pair contains a true input.
    cnf.append([-e, a, b])
    cnf.append([-e, a, c])
    cnf.append([-e, b, c])
    # at least two true -> e: no pair may both be true while e is false.
    cnf.append([-a, -b, e])
    cnf.append([-a, -c, e])
    cnf.append([-b, -c, e])
    return e


def _add3(cnf: CNF, a: int, b: int, c: int) -> Tuple[int, int]:
    """Add three bits: a+b+c = sum + 2*carry.  Returns (sum, carry)."""
    s = _add_xor3(cnf, a, b, c)
    carry = _add_threshold2_of3(cnf, a, b, c)
    return s, carry


def _add_not_equal(cnf: CNF, a: Sequence[int], b: Sequence[int], b_truth: int) -> None:
    """Add the constraint that two bit vectors differ in at least one bit."""
    diffs: List[int] = []
    for x, y in zip(a, b):
        d = new_var(cnf)
        # d <-> x xor y
        cnf.append([x, y, -d])
        cnf.append([-x, -y, -d])
        cnf.append([x, -y, d])
        cnf.append([-x, y, d])
        diffs.append(d)
    cnf.append(diffs)


def _build_odd_quotient(
    cnf: CNF,
    c: int,
    x: Sequence[int],
    b: int,
    true_var: int,
    false_var: int,
    out_width: int,
) -> List[int]:
    """Build q=(3*x+c)/2 for x with x[0]=1 (an odd integer).

    x supplies bits 0..b-1; q has out_width bits.  The caller supplies the
    fixed true/false literals.  Two three-input ripple-carry chains are used:
    first x+2x, then add c.  Every carry in a three-input adder is one bit.

    The output may be wider than b.  This lets the caller compute the odd
    branch without overflow even for an even state (where it is not selected),
    then conditionally require the selected odd quotient to fit in b bits.
    """
    carry_x2x = false_var
    carry_c = false_var
    q: List[int] = []
    for j in range(out_width + 2):
        a = x[j] if j < b else false_var
        bb = x[j - 1] if 1 <= j <= b else false_var
        cb = true_var if ((c >> j) & 1) else false_var
        s1, carry_x2x_next = _add3(cnf, a, bb, carry_x2x)
        s, carry_c_next = _add3(cnf, s1, cb, carry_c)
        if j == 0:
            # 3*x+c is even: its least significant bit is zero.
            cnf.append([-s])
        elif j <= out_width:
            q.append(s)
        else:
            # No bit beyond position out_width: the quotient fits out_width bits.
            cnf.append([-s])
            cnf.append([-carry_c_next])
        carry_x2x = carry_x2x_next
        carry_c = carry_c_next
    assert len(q) == out_width
    return q


def build_cnf(c: int, b: int, L: int, K: int, card_encoding: int = EncType.seqcounter,
              exact_period: bool = True) -> Tuple[CNF, List[List[int]], List[int]]:
    """Build the CNF.

    Returns (cnf, state_vars, parity_vars), where state_vars[i][j] is bit j of
    n_i and parity_vars[i] is n_i[0].
    """
    if c not in (1, 5):
        raise ValueError("c must be 1 or 5")
    if b < 1:
        raise ValueError("b must be positive")
    if L < 1:
        raise ValueError("L must be positive")
    if not (0 <= K <= L):
        raise ValueError("K must be in [0, L]")

    cnf = CNF()
    true_var = new_var(cnf)
    false_var = new_var(cnf)
    cnf.append([true_var])   # unit: true_var is true
    cnf.append([-false_var]) # unit: false_var is false

    state_vars: List[List[int]] = []
    for _ in range(L):
        state_vars.append([new_var(cnf) for _ in range(b)])
    parity_vars = [row[0] for row in state_vars]

    # For each transition, compute q = (3*x+c)/2 where x has LSB forced to 1
    # (equal to n_i when n_i is odd and irrelevant when n_i is even), then mux.
    for i in range(L):
        x = [true_var] + [state_vars[i][j] for j in range(1, b)]
        out_width = b + 2
        q = _build_odd_quotient(cnf, c, x, b, true_var, false_var, out_width)
        # q can be wider than b when p is false; only the selected odd branch
        # must fit in b bits.
        for j in range(b, out_width):
            cnf.append([-state_vars[i][0], -q[j]])

        p = state_vars[i][0]
        nxt = state_vars[(i + 1) % L]
        for j in range(b):
            even_bit = state_vars[i][j + 1] if j + 1 < b else false_var
            odd_bit = q[j]
            out = nxt[j]
            # out <-> (p ? odd_bit : even_bit)
            cnf.append([-p, -odd_bit, out])
            cnf.append([-p, odd_bit, -out])
            cnf.append([p, -even_bit, out])
            cnf.append([p, even_bit, -out])

    # Enforce that L is the exact (minimal positive) period, not just a
    # multiple of a shorter period.  n_i != n_0 for every 1 <= i < L.
    if exact_period:
        for i in range(1, L):
            _add_not_equal(cnf, state_vars[i], state_vars[0], true_var)

    # The sequential-counter equality is added last so cnf.nv is current.
    if K > 0:
        enc = CardEnc.equals(
            lits=parity_vars,
            bound=K,
            top_id=cnf.nv,
            encoding=card_encoding,
        )
        cnf.extend(enc.clauses)
        if enc.nv > cnf.nv:
            cnf.nv = enc.nv
    else:
        for p in parity_vars:
            cnf.append([-p])

    return cnf, state_vars, parity_vars


def shortcut_step(n: int, c: int) -> int:
    return (3 * n + c) // 2 if (n & 1) else n // 2


def canonical_cycle(cycle: Sequence[int]) -> List[int]:
    if not cycle:
        return []
    i = min(range(len(cycle)), key=lambda k: cycle[k])
    return list(cycle[i:]) + list(cycle[:i])


def verify_model(
    c: int,
    b: int,
    L: int,
    K: int,
    model: Sequence[int],
    state_vars: Sequence[Sequence[int]],
) -> Tuple[List[int], List[int]]:
    truth = set(lit for lit in model if lit > 0)

    def bit(v: int) -> int:
        return 1 if v in truth else 0

    states = []
    for row in state_vars:
        n = sum(bit(v) << j for j, v in enumerate(row))
        states.append(n)

    if len(states) != L:
        raise AssertionError("wrong state count")
    for n in states:
        if not (1 <= n < (1 << b)):
            raise AssertionError(f"state outside positive b-bit range: {n}")
    for i, n in enumerate(states):
        if shortcut_step(n, c) != states[(i + 1) % L]:
            raise AssertionError(
                f"transition mismatch at {i}: T({n})={shortcut_step(n,c)} != {states[(i+1)%L]}"
            )
    odd_count = sum(n & 1 for n in states)
    if odd_count != K:
        raise AssertionError(f"odd-step count {odd_count} != requested {K}")
    return states, canonical_cycle(states)


def solve_instance(
    c: int,
    b: int,
    L: int,
    K: int,
    solver_name: str = DEFAULT_SOLVER,
    card_encoding: int = EncType.seqcounter,
) -> InstanceResult:
    if K == 0:
        return InstanceResult(c, b, L, K, "SKIPPED", 0, 0, 0.0, 0.0, 0.0, solver_name,
                              note="K=0 gives only the fixed point 0 for c=1 or 5; positive cycles need K>=1")
    if (1 << L) <= 3 ** K:
        return InstanceResult(c, b, L, K, "SKIPPED", 0, 0, 0.0, 0.0, 0.0, solver_name,
                              note="2^L <= 3^K: positive cycle product inequality is impossible")

    t0 = time.perf_counter()
    cnf, state_vars, _ = build_cnf(c, b, L, K, card_encoding=card_encoding, exact_period=True)
    t1 = time.perf_counter()
    with Solver(name=solver_name, bootstrap_with=cnf.clauses) as solver:
        sat = solver.solve()
        t2 = time.perf_counter()
        if sat:
            model = solver.get_model()
            try:
                states, canon = verify_model(c, b, L, K, model, state_vars)
            except AssertionError as exc:
                return InstanceResult(
                    c, b, L, K, "ERROR", cnf.nv, len(cnf.clauses),
                    t1 - t0, t2 - t1, t2 - t0, solver_name,
                    note=f"model verification failed: {exc}",
                )
            return InstanceResult(
                c, b, L, K, "SAT", cnf.nv, len(cnf.clauses),
                t1 - t0, t2 - t1, t2 - t0, solver_name,
                cycle=states,
                parity_count=sum(n & 1 for n in states),
                canonical_cycle=canon,
                note="model independently checked by shortcut_step and parity count",
            )
        return InstanceResult(
            c, b, L, K, "UNSAT", cnf.nv, len(cnf.clauses),
            t1 - t0, t2 - t1, t2 - t0, solver_name,
            note="finite instance only",
        )


def _blocking_clauses_for_rotations(
    c: int,
    b: int,
    L: int,
    states: Sequence[int],
    state_vars: Sequence[Sequence[int]],
) -> List[List[int]]:
    """Clauses that block all L time-rotations of a concrete cycle."""
    clauses: List[List[int]] = []
    for shift in range(L):
        rotated = list(states[shift:]) + list(states[:shift])
        clause: List[int] = []
        for i, n in enumerate(rotated):
            for j, var in enumerate(state_vars[i]):
                clause.append(-var if ((n >> j) & 1) else var)
        clauses.append(clause)
    return clauses


def enumerate_cycles(
    c: int,
    b: int,
    L: int,
    K: int,
    solver_name: str = DEFAULT_SOLVER,
    card_encoding: int = EncType.seqcounter,
    max_new_cycles: int = 100,
    time_limit_s: Optional[float] = None,
) -> Dict[str, Any]:
    """Enumerate all distinct cycles for one exact-(b,L,K) instance.

    Returns a JSON-friendly dictionary.  Models that rotate the same cycle are
    blocked after the first occurrence, using exact-assignment clauses for all
    L rotations of that cycle.
    """
    if K == 0 or (1 << L) <= 3 ** K:
        return {
            "c": c, "b": b, "L": L, "K": K,
            "status": "SKIPPED", "n_vars": 0, "n_clauses": 0,
            "build_s": 0.0, "solve_s": 0.0, "total_s": 0.0,
            "solver": solver_name, "cycles": [], "models_seen": 0,
            "note": "no positive cycle possible by product inequality or K=0",
        }

    t0 = time.perf_counter()
    cnf, state_vars, _ = build_cnf(
        c, b, L, K, card_encoding=card_encoding, exact_period=True
    )
    t1 = time.perf_counter()
    cycles: List[List[int]] = []
    cycle_set = set()
    models_seen = 0
    timed_out = False
    with Solver(name=solver_name, bootstrap_with=cnf.clauses) as solver:
        while len(cycles) < max_new_cycles:
            if time_limit_s is not None and time.perf_counter() - t1 > time_limit_s:
                timed_out = True
                break
            if not solver.solve():
                break
            model = solver.get_model()
            models_seen += 1
            states, canon = verify_model(c, b, L, K, model, state_vars)
            key = tuple(canon)
            if key not in cycle_set:
                cycle_set.add(key)
                cycles.append(canon)
            # Block every rotation of this concrete model, whether new or not.
            for clause in _blocking_clauses_for_rotations(c, b, L, states, state_vars):
                solver.add_clause(clause)
        t2 = time.perf_counter()

    status = "SAT" if cycles else ("TIMEOUT" if timed_out else "UNSAT")
    return {
        "c": c, "b": b, "L": L, "K": K,
        "status": status,
        "n_vars": cnf.nv, "n_clauses": len(cnf.clauses),
        "build_s": t1 - t0,
        "solve_s": t2 - t1,
        "total_s": t2 - t0,
        "solver": solver_name,
        "cycles": cycles,
        "models_seen": models_seen,
        "note": "all models up to max_new_cycles/time_limit; exact period L",
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--c", type=int, choices=(1, 5), required=True)
    p.add_argument("--b", type=int, required=True, help="numbers must be < 2^b")
    p.add_argument("--L", type=int, required=True, help="period / number of shortcut steps")
    p.add_argument("--K", type=int, required=True, help="number of odd steps")
    p.add_argument("--solver", default=DEFAULT_SOLVER)
    p.add_argument("--json", action="store_true", help="print one JSON object")
    p.add_argument("--enumerate", action="store_true", help="enumerate distinct cycles")
    p.add_argument("--max-cycles", type=int, default=100)
    p.add_argument("--time-limit", type=float, default=None)
    args = p.parse_args(argv)

    if args.enumerate:
        d = enumerate_cycles(
            args.c, args.b, args.L, args.K,
            solver_name=args.solver,
            max_new_cycles=args.max_cycles,
            time_limit_s=args.time_limit,
        )
        res = None
    else:
        res = solve_instance(args.c, args.b, args.L, args.K, solver_name=args.solver)
        d = asdict(res)
    if args.json:
        print(json.dumps(d, sort_keys=True))
    else:
        for key, val in d.items():
            print(f"{key}: {val}")
    ok = d["status"] in ("SAT", "UNSAT", "SKIPPED")
    if res is not None:
        ok = res.status in ("SAT", "UNSAT", "SKIPPED")
    return 0 if ok else 2


if __name__ == "__main__":
    raise SystemExit(main())
