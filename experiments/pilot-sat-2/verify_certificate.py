#!/usr/bin/env python3
"""Independent exact checks for the pilot-sat-2 affine certificates.

Run from the repository root:
  experiments/pilot-sat-2/.venv/bin/python experiments/pilot-sat-2/verify_certificate.py

This file deliberately does not import matrix_search.py.  It re-implements
affine-map composition and the pointwise order conditions directly from the
JSON certificates.  It also uses Z3 for an unbounded one-dimensional
contradiction, which is not a certificate of nontermination: it only concerns
the restricted 1D affine interpretation class described in RESULT.md.

Word convention: word a1...ak denotes the map
    F_a1 o ... o F_ak,
so the rightmost letter is applied to the vector first.  Each
F_a(x)=M_a x+b_a has nonnegative integer matrix and constant entries, and
(M_a)_{0,0} >= 1.
"""
from __future__ import annotations
import json, random, time
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent


def identity(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)]
            for i in range(n)]


def word_coefficients(word, matrices, constants, d):
    """Return (M,b) for F_a1 o ... o F_ak, composed right to left."""
    M = identity(d)
    b = [0] * d
    for a in reversed(word):
        Ma, ba = matrices[a], constants[a]
        b = [sum(Ma[i][j] * b[j] for j in range(d)) + ba[i]
             for i in range(d)]
        M = matmul(Ma, M)
    return M, b


def apply_word(word, matrices, constants, d, x):
    """Evaluate F_a1 o ... o F_ak at x; rightmost letter acts first."""
    y = list(x)
    for a in reversed(word):
        Ma, ba = matrices[a], constants[a]
        y = [sum(Ma[i][j] * y[j] for j in range(d)) + ba[i]
             for i in range(d)]
    return y


def ordered(lv, rv):
    """The well-founded order: first coordinate strict, rest non-strict."""
    return lv[0] > rv[0] and all(lv[i] >= rv[i] for i in range(1, len(lv)))


def check_certificate(system, matrices, constants, matrix_bound,
                      constant_bound, sample_points):
    d = system["dimension"]
    alphabet = system["alphabet"]
    errors = []
    for a in alphabet:
        if a not in matrices or a not in constants:
            errors.append(f"missing interpretation for {a!r}")
            continue
        M, b = matrices[a], constants[a]
        if len(M) != d or any(len(row) != d for row in M):
            errors.append(f"{a!r} matrix is not {d}x{d}")
            continue
        if len(b) != d:
            errors.append(f"{a!r} constant is not length {d}")
        for row in M:
            for x in row:
                if not isinstance(x, int) or x < 0:
                    errors.append(f"{a!r} has negative/non-integer matrix entry")
                elif x > matrix_bound:
                    errors.append(f"{a!r} matrix entry {x} exceeds {matrix_bound}")
        for x in b:
            if not isinstance(x, int) or x < 0:
                errors.append(f"{a!r} has negative/non-integer constant")
            elif x > constant_bound:
                errors.append(f"{a!r} constant {x} exceeds {constant_bound}")
        if M[0][0] < 1:
            errors.append(f"{a!r} has M[0][0] < 1")
    rules = []
    ok = not errors
    for l, r in system["rules"]:
        LM, Lb = word_coefficients(l, matrices, constants, d)
        RM, Rb = word_coefficients(r, matrices, constants, d)
        Md = [[LM[i][j] - RM[i][j] for j in range(d)] for i in range(d)]
        bd = [Lb[i] - Rb[i] for i in range(d)]
        coeff_ok = (all(Md[i][j] >= 0 for i in range(d) for j in range(d))
                    and bd[0] >= 1 and all(bd[i] >= 0 for i in range(1, d)))
        samples = []
        samples_ok = True
        for x in sample_points:
            lv = apply_word(l, matrices, constants, d, x)
            rv = apply_word(r, matrices, constants, d, x)
            good = ordered(lv, rv)
            samples_ok = samples_ok and good
            samples.append({"x": list(x), "lhs": lv, "rhs": rv,
                            "ordered": good})
        rules.append({"lhs": l, "rhs": r,
                      "matrix_diff": Md, "constant_diff": bd,
                      "pointwise_order_conditions": coeff_ok,
                      "samples": samples})
        ok = ok and coeff_ok and samples_ok
    return {"ok": ok, "errors": errors, "rules": rules}


def random_context_check(system, matrices, constants, d, rng, trials):
    alphabet = system["alphabet"]
    failures = []
    for _ in range(trials):
        l, r = rng.choice(system["rules"])
        u = "".join(rng.choice(alphabet) for _ in range(rng.randrange(0, 4)))
        v = "".join(rng.choice(alphabet) for _ in range(rng.randrange(0, 4)))
        x = [rng.randrange(0, 50) for _ in range(d)]
        lv = apply_word(u + l + v, matrices, constants, d, x)
        rv = apply_word(u + r + v, matrices, constants, d, x)
        if not ordered(lv, rv):
            failures.append({"u": u, "l": l, "v": v, "r": r, "x": x,
                             "lhs": lv, "rhs": rv})
            break
    return {"ok": not failures, "trials": trials, "failures": failures}


def symbolic_mult_const(word, m, p):
    """For 1D F_a(x)=m_a*x+p_a, return (multiplier, constant) for a word."""
    mult = z3.IntVal(1)
    const = z3.IntVal(0)
    for a in reversed(word):
        const = m[a] * const + p[a]
        mult = m[a] * mult
    return mult, const


def check_no_1d(system):
    m = {a: z3.Int(f"m_{a}") for a in system["alphabet"]}
    p = {a: z3.Int(f"p_{a}") for a in system["alphabet"]}
    s = z3.Solver()
    for a in system["alphabet"]:
        s.add(m[a] >= 1, p[a] >= 0)
    for l, r in system["rules"]:
        ml, pl = symbolic_mult_const(l, m, p)
        mr, pr = symbolic_mult_const(r, m, p)
        s.add(ml >= mr, pl >= pr + 1)
    t0 = time.monotonic()
    res = s.check()
    return {"status": str(res), "seconds": time.monotonic() - t0,
            "reason": s.reason_unknown() if res != z3.unsat else ""}


def main():
    rng = random.Random(20261213)
    out = {"certificates": {}, "one_dimensional_obstruction": None}
    summary_ok = True
    for d in (2, 3):
        path = HERE / f"certificate_d{d}.json"
        cert = json.loads(path.read_text())
        system = dict(cert["system"], dimension=d)
        matrices, constants = cert["matrices"], cert["constants"]
        sample_points = [tuple(rng.randrange(0, 30) for _ in range(d))
                         for _ in range(100)]
        exact = check_certificate(system, matrices, constants,
                                  cert["matrix_bound"], cert["constant_bound"],
                                  sample_points)
        ctx = random_context_check(system, matrices, constants, d, rng, 2000)
        ok = exact["ok"] and ctx["ok"]
        summary_ok = summary_ok and ok
        out["certificates"][f"d{d}"] = {
            "file": path.name,
            "exact_rule_check_ok": exact["ok"],
            "errors": exact["errors"],
            "random_rule_samples": len(sample_points),
            "random_context_trials": ctx["trials"],
            "random_context_ok": ctx["ok"],
            "context_failures": ctx["failures"],
            "rules": exact["rules"],
        }
    system = json.loads((HERE / "certificate_d2.json").read_text())["system"]
    one_d = check_no_1d(system)
    out["one_dimensional_obstruction"] = one_d
    summary_ok = summary_ok and one_d["status"] == "unsat"
    out["all_checks_ok"] = summary_ok
    (HERE / "certificate_check.json").write_text(json.dumps(out, indent=2) + "\n")
    brief = {
        "all_checks_ok": summary_ok,
        "d2": {k: v for k, v in out["certificates"]["d2"].items()
               if k != "rules"},
        "d3": {k: v for k, v in out["certificates"]["d3"].items()
               if k != "rules"},
        "one_dimensional": one_d,
    }
    print(json.dumps(brief, indent=2, sort_keys=True))
    return 0 if summary_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
