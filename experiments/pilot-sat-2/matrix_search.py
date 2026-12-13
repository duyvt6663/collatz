"""Helpers for natural-number matrix interpretations of string rewriting.

The pilot experiment uses the *affine* interpretation class implemented near
the bottom of this file: each letter a maps to F_a(x) = M_a x + b_a with
nonnegative integer matrices/constants and (M_a)[0][0] >= 1.  A rule l -> r is
certified when F_l - F_r has nonnegative coefficients and a constant vector
with strict first coordinate.  See SRS.md for the soundness argument.

The earlier `solve`/`check_certificate` functions in this file are an older,
more restricted entrywise matrix-product helper retained for comparison and
tests; they are not what `run_experiment.py` calls.
"""
from __future__ import annotations
import argparse, itertools, json, time
from pathlib import Path

try:
    import z3
except Exception as e:
    z3 = None
    Z3_IMPORT_ERROR = e
else:
    Z3_IMPORT_ERROR = None


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[sum(A[i][k] * B[k][j] for k in range(m)) for j in range(p)]
            for i in range(n)]


def identity(d):
    return [[1 if i == j else 0 for j in range(d)] for i in range(d)]


def word_matrix(word, mats, d):
    M = identity(d)
    for a in word:
        M = matmul(M, mats[a])
    return M


def check_certificate(system: dict, mats: dict) -> dict:
    """Exact integer check of every certificate condition."""
    alphabet = system["alphabet"]
    d = system["dimension"]
    B = system.get("entry_upper_bound")
    errors = []
    for a in alphabet:
        if a not in mats:
            errors.append(f"missing matrix for {a!r}")
            continue
        M = mats[a]
        if len(M) != d or any(len(row) != d for row in M):
            errors.append(f"matrix for {a!r} is not {d}x{d}")
        for row in M:
            for x in row:
                if not isinstance(x, int) or x < 1:
                    errors.append(f"matrix for {a!r} has non-positive/non-integer entry {x!r}")
                elif B is not None and x > B:
                    errors.append(f"matrix for {a!r} has entry {x} > bound {B}")
    if errors:
        return {"ok": False, "errors": errors}
    rows = []
    ok = True
    for l, r in system["rules"]:
        L = word_matrix(l, mats, d)
        R = word_matrix(r, mats, d)
        nonincrease = all(L[i][j] >= R[i][j] for i in range(d) for j in range(d))
        strict = any(L[i][j] > R[i][j] for i in range(d) for j in range(d))
        entries_l = sum(sum(row) for row in L)
        entries_r = sum(sum(row) for row in R)
        row = {"lhs": l, "rhs": r, "lhs_matrix": L, "rhs_matrix": R,
               "entrywise_nonincrease": nonincrease,
               "some_entry_strict": strict,
               "lhs_entry_sum": entries_l, "rhs_entry_sum": entries_r}
        rows.append(row)
        ok = ok and nonincrease and strict and entries_l > entries_r
    return {"ok": ok, "dimension": d, "rules": rows}


def solve(system: dict, timeout_ms: int, seed: int = 0):
    if z3 is None:
        return {"status": "z3_unavailable", "error": str(Z3_IMPORT_ERROR)}
    alphabet = system["alphabet"]
    d = system["dimension"]
    B = system["entry_upper_bound"]
    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    if seed:
        solver.set(random_seed=seed)
    # One integer variable per matrix entry.  Products are nonlinear because
    # letters occur several times, so this is a QF_NIA query.
    X = {(a, i, j): z3.Int(f"M_{a}_{i}_{j}") for a in alphabet
         for i in range(d) for j in range(d)}
    for v in X.values():
        solver.add(v >= 1, v <= B)
    constraints = []
    for l, r in system["rules"]:
        for i in range(d):
            for j in range(d):
                constraints.append(_entry_expr(l, X, d, i, j) >=
                                   _entry_expr(r, X, d, i, j))
        # At least one entry is strict.  Disjunction is fine.
        diffs = []
        for i in range(d):
            for j in range(d):
                diffs.append(_entry_expr(l, X, d, i, j) >
                             _entry_expr(r, X, d, i, j))
        constraints.append(z3.Or(*diffs))
    solver.add(constraints)
    t0 = time.monotonic()
    res = solver.check()
    elapsed = time.monotonic() - t0
    if res == z3.sat:
        model = solver.model()
        vals = {a: [[model.eval(X[(a, i, j)], model_completion=True).as_long()
                     for j in range(d)] for i in range(d)] for a in alphabet}
        return {"status": "sat", "seconds": elapsed, "matrices": vals,
                "dimension": d, "entry_upper_bound": B}
    if res == z3.unsat:
        return {"status": "unsat", "seconds": elapsed, "dimension": d,
                "entry_upper_bound": B}
    return {"status": "unknown", "seconds": elapsed, "reason": solver.reason_unknown(),
            "dimension": d, "entry_upper_bound": B}


def _product_terms(word, d, i, j):
    """Yield tuples of variable keys (letter,row,col) for entry (i,j) of the
    product of the letter matrices in `word`, starting with identity."""
    if not word:
        return [()] if i == j else []
    # DP over positions: state -> list of variable-key tuples.
    states = {(i, k): [((word[0], i, k),)] for k in range(d)}
    for a in word[1:]:
        nxt = {}
        for (row, col), terms in states.items():
            for k in range(d):
                for term in terms:
                    nxt.setdefault((row, k), []).append(term + ((a, col, k),))
        states = nxt
    return states.get((i, j), [])


def _entry_expr(word, X, d, i, j):
    """Z3 expression for entry (i,j) of the product for `word`."""
    terms = _product_terms(word, d, i, j)
    vals = []
    for term in terms:
        if term:
            vals.append(z3.Product(*[X[key] for key in term]))
        else:
            vals.append(z3.IntVal(1))
    return z3.Sum(vals) if vals else z3.IntVal(0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("system_json", type=Path)
    ap.add_argument("--timeout-ms", type=int, default=30000)
    ap.add_argument("--seed", type=int, default=0)
    args = ap.parse_args()
    system = json.loads(args.system_json.read_text())
    for k in (2, 3):
        system["dimension"] = k
        for B in (1, 2, 3, 4, 6, 8):
            system["entry_upper_bound"] = B
            out = solve(system, args.timeout_ms, args.seed)
            print(json.dumps({"dimension": k, "bound": B, **out}, sort_keys=True))
            if out.get("status") == "sat":
                cert = check_certificate(system, out["matrices"])
                print(json.dumps({"verify": cert}, sort_keys=True))
                return 0


if __name__ == "__main__":
    raise SystemExit(main())


# ---------------------------------------------------------------------------
# Affine natural-number matrix interpretations
# ---------------------------------------------------------------------------
# Each letter a is interpreted as F_a(x) = M_a x + b_a, with M_a in N^{d x d}
# and b_a in N^d.  A word is the composition of its letters' maps.  Vectors are
# ordered by x > y iff x_1 > y_1 and x_i >= y_i for i >= 2.  This relation is
# well-founded and every F_a is strictly monotone when M_a has nonnegative
# entries and (M_a)_{11} > 0.  For a rule l -> r we require the difference
# F_l-F_r to have nonnegative coefficients and a first-coordinate constant at
# least 1; hence the inequality holds pointwise on all of N^d.  This is an
# affine matrix interpretation (the usual natural-number matrix-interpretation
# shape for unary term constructors).


def affine_word_expr(word, M, b, d):
    """Return (M_word, b_word) as Z3 expressions for composition F_word."""
    Mw = [[_entry_expr(word, M, d, i, j) for j in range(d)] for i in range(d)]
    bw = []
    for i in range(d):
        terms = []
        for p, a in enumerate(word):
            prefix = word[:p]
            for j in range(d):
                c = _entry_expr(prefix, M, d, i, j)
                terms.append(c * b[(a, j)])
        bw.append(z3.Sum(terms) if terms else z3.IntVal(0))
    return Mw, bw


def solve_affine(system: dict, timeout_ms: int, seed: int = 0):
    if z3 is None:
        return {"status": "z3_unavailable", "error": str(Z3_IMPORT_ERROR)}
    alphabet = system["alphabet"]
    d = system["dimension"]
    Bm = system["entry_upper_bound"]
    Bb = system.get("constant_upper_bound", Bm)
    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    if seed:
        solver.set(random_seed=seed)
    M = {(a, i, j): z3.Int(f"M_{a}_{i}_{j}") for a in alphabet
         for i in range(d) for j in range(d)}
    b = {(a, i): z3.Int(f"b_{a}_{i}") for a in alphabet for i in range(d)}
    for v in M.values():
        solver.add(v >= 0, v <= Bm)
    for v in b.values():
        solver.add(v >= 0, v <= Bb)
    for a in alphabet:
        solver.add(M[(a, 0, 0)] >= 1)   # strict monotonicity of F_a
    for l, r in system["rules"]:
        LM, Lb = affine_word_expr(l, M, b, d)
        RM, Rb = affine_word_expr(r, M, b, d)
        for i in range(d):
            for j in range(d):
                solver.add(LM[i][j] >= RM[i][j])
        for i in range(d):
            if i == 0:
                solver.add(Lb[i] >= Rb[i] + 1)
            else:
                solver.add(Lb[i] >= Rb[i])
    t0 = time.monotonic()
    res = solver.check()
    elapsed = time.monotonic() - t0
    if res == z3.sat:
        model = solver.model()
        mats = {a: [[model.eval(M[(a, i, j)], model_completion=True).as_long()
                     for j in range(d)] for i in range(d)] for a in alphabet}
        consts = {a: [model.eval(b[(a, i)], model_completion=True).as_long()
                       for i in range(d)] for a in alphabet}
        return {"status": "sat", "seconds": elapsed, "matrices": mats,
                "constants": consts, "dimension": d,
                "entry_upper_bound": Bm, "constant_upper_bound": Bb}
    if res == z3.unsat:
        return {"status": "unsat", "seconds": elapsed, "dimension": d,
                "entry_upper_bound": Bm, "constant_upper_bound": Bb}
    return {"status": "unknown", "seconds": elapsed,
            "reason": solver.reason_unknown(), "dimension": d,
            "entry_upper_bound": Bm, "constant_upper_bound": Bb}


def affine_eval_word(word, mats, consts, d, x):
    for a in reversed(word):
        M = mats[a]
        bx = consts[a]
        x = [sum(M[i][j] * x[j] for j in range(d)) + bx[i] for i in range(d)]
    return x


def check_affine_certificate(system: dict, mats: dict, consts: dict,
                             sample_points=None) -> dict:
    """Exact check of the affine certificate plus pointwise samples."""
    alphabet = system["alphabet"]
    d = system["dimension"]
    Bm = system.get("entry_upper_bound")
    Bb = system.get("constant_upper_bound", Bm)
    errors = []
    for a in alphabet:
        if a not in mats or a not in consts:
            errors.append(f"missing matrix/constant for {a!r}")
            continue
        M, b = mats[a], consts[a]
        if len(M) != d or any(len(row) != d for row in M):
            errors.append(f"matrix for {a!r} is not {d}x{d}")
        if len(b) != d:
            errors.append(f"constant for {a!r} is not length {d}")
        for row in M:
            for x in row:
                if not isinstance(x, int) or x < 0:
                    errors.append(f"{a!r} matrix has negative/non-int entry {x!r}")
                elif Bm is not None and x > Bm:
                    errors.append(f"{a!r} matrix entry {x} > {Bm}")
        for x in b:
            if not isinstance(x, int) or x < 0:
                errors.append(f"{a!r} constant has negative/non-int entry {x!r}")
            elif Bb is not None and x > Bb:
                errors.append(f"{a!r} constant {x} > {Bb}")
        if M[0][0] < 1:
            errors.append(f"{a!r} has M[0][0] < 1, so it is not strictly monotone")
    if errors:
        return {"ok": False, "errors": errors}
    # Symbolic difference check with integer coefficient arithmetic.
    def affine_coeffs(word):
        # coefficient matrix and constant vector from direct integer matrices
        Mc = identity(d)
        bc = [0] * d
        # Compose from right to left: F_word = F_a1 o ...
        for a in reversed(word):
            Ma, ba = mats[a], consts[a]
            bc = [sum(Ma[i][j] * bc[j] for j in range(d)) + ba[i]
                  for i in range(d)]
            Mc = matmul(Ma, Mc)
        return Mc, bc
    rows = []
    ok = True
    for l, r in system["rules"]:
        LM, Lb = affine_coeffs(l)
        RM, Rb = affine_coeffs(r)
        Md = [[LM[i][j] - RM[i][j] for j in range(d)] for i in range(d)]
        bd = [Lb[i] - Rb[i] for i in range(d)]
        cond = all(Md[i][j] >= 0 for i in range(d) for j in range(d))
        cond = cond and bd[0] >= 1 and all(bd[i] >= 0 for i in range(1, d))
        row = {"lhs": l, "rhs": r, "matrix_diff": Md, "constant_diff": bd,
               "pointwise_order_conditions": cond}
        if sample_points:
            samples = []
            for x in sample_points:
                lv = affine_eval_word(l, mats, consts, d, list(x))
                rv = affine_eval_word(r, mats, consts, d, list(x))
                ordered = lv[0] > rv[0] and all(lv[i] >= rv[i] for i in range(1, d))
                samples.append({"x": list(x), "lhs": lv, "rhs": rv, "ordered": ordered})
                cond = cond and ordered
            row["samples"] = samples
        rows.append(row)
        ok = ok and cond
    return {"ok": ok, "dimension": d, "rules": rows}
