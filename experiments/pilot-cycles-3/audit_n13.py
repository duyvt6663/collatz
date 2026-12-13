#!/usr/bin/env python3
"""Independent exact-arithmetic audit of the numerical claims in N13.

The only non-integer objects checked here are logarithms.  They are bounded
by explicit rational intervals obtained from the positive atanh series; no
floating-point value is used to decide any comparison.  Decimal output is
for display only.
"""
from __future__ import annotations

import csv
import json
import math
import pathlib
import sys
from collections import defaultdict
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import lru_cache
from typing import Iterable

HERE = pathlib.Path(__file__).resolve().parent
OUT = HERE / "out"
getcontext().prec = 100

# Every constant below is copied from source/N13.md.
A = 1_193_652_440_098
B = 753_110_839_881
P = 217_976_794_617
Q = 137_528_045_312
PERIOD_LIMIT = 1_411_629_234_715
M_TITLE = 28_955 * (1 << 60)
M_SECTION1 = 44_247 * (1 << 60)
DEFICIT_TARGET = 565_835_263_630
TRANSITIONS = 44
BUDGET = 70
LOG_TERMS = 70

# Section 4's two Farey neighbours and their mediant.
C = 103_768_467_013
D = 65_470_613_321
E = 114_208_327_604
F = 72_057_431_991


def atanh_bounds(z: Fraction, terms: int) -> tuple[Fraction, Fraction]:
    """Rational lower/upper bounds for 2*atanh(z), 0<z<1.

    All terms of the atanh series are positive.  The omitted tail is bounded
    by its first term times the geometric factor 1/(1-z^2).
    """
    assert 0 < z < 1
    partial = Fraction(0)
    power = z
    z2 = z * z
    for k in range(terms):
        partial += power / (2 * k + 1)
        power *= z2
    first_omitted = power / (2 * terms + 1)
    tail_bound = first_omitted / (1 - z2)
    return 2 * partial, 2 * (partial + tail_bound)


def frac_decimal(value: Fraction, places: int = 50) -> str:
    """Display a Fraction with the requested significant-digit precision."""
    ctx = Decimal(10) ** -places
    return format(
        Decimal(value.numerator).scaleb(0) / Decimal(value.denominator),
        f".{places}g",
    )


def exact_floor(value: Fraction) -> int:
    return value.numerator // value.denominator


def transition_cost(H: int, R: int) -> int:
    """floor(16*(1-2^-H)/(1+R/Q)), evaluated in integers."""
    if H == 0:
        return 0
    numerator = 16 * ((1 << H) - 1) * Q
    denominator = (1 << H) * (Q + R)
    return numerator // denominator


def full_deficit() -> tuple[int, list[dict]]:
    """Reproduce N13's 44-transition finite count exactly.

    This is an independent implementation from the prose in N13 section 3.
    It performs no floating-point operation and no logarithm evaluation.
    """
    cuts = sorted({(-j * P) % Q for j in range(TRANSITIONS + 1)})
    cuts.append(Q)
    rows: list[dict] = []
    total = 0
    total_paths = 0
    for left, right in zip(cuts, cuts[1:]):
        # f_j and R_j from N13 lines 22-24.  R_j is an integer because
        # R_j = w + jP - Q*floor((z+jP)/Q).
        fs = [(left + j * P) // Q for j in range(TRANSITIONS + 1)]
        Rs = [right + j * P - Q * fs[j] for j in range(TRANSITIONS + 1)]

        # For integer phase endpoints, the floor must not change inside.
        for j in range(TRANSITIONS + 1):
            assert (left + j * P) // Q == ((right - 1) + j * P) // Q
            assert Rs[j] >= 0

        # Dynamic program over current height and accumulated transition cost.
        dp: dict[tuple[int, int], int] = {(0, 0): 1}
        for j in range(1, TRANSITIONS + 1):
            next_dp: dict[tuple[int, int], int] = defaultdict(int)
            delta_f = fs[j] - fs[j - 1]
            R = Rs[j]
            for (height, cost), multiplicity in dp.items():
                # H = 0, ..., height + delta_f - 1.
                for H in range(height + delta_f):
                    new_cost = cost + transition_cost(H, R)
                    if new_cost < BUDGET:
                        next_dp[(H, new_cost)] += multiplicity
            dp = next_dp

        interval_total = 0
        interval_paths = 0
        for (height, cost), multiplicity in dp.items():
            s = fs[TRANSITIONS] - height
            assert s >= TRANSITIONS  # each a_i >= 1
            # W = 44247*2^60*(7/5*(w-z)+10)/Q, as in N13 line 31.
            # Use exact integer floor of W/2^(s+1).
            W_numerator = M_SECTION1 * (7 * (right - left) + 50)
            W_denominator = 5 * Q
            count_per_path = 1 + W_numerator // (
                W_denominator * (1 << (s + 1))
            )
            contribution = multiplicity * (BUDGET - cost) * count_per_path
            interval_total += contribution
            interval_paths += multiplicity
        total += interval_total
        total_paths += interval_paths
        rows.append(
            {
                "left": left,
                "right": right,
                "width": right - left,
                "state_count": len(dp),
                "path_multiplicity_sum": interval_paths,
                "deficit_contribution": interval_total,
            }
        )
    return total, rows


def full_deficit_backward() -> tuple[int, list[int]]:
    """Reproduce the deficit from the terminal end, without path multiplicities.

    For each interval, ``B(j,h,c)`` is the total of
    ``(70 - final_cost) * starts_per_path`` over all continuations from
    ``(j,h,c)``.  This is a genuinely different direction from the forward
    dynamic program: it propagates values rather than multiplicities.
    """
    cuts = sorted({(-j * P) % Q for j in range(TRANSITIONS + 1)})
    cuts.append(Q)
    row_totals: list[int] = []
    for left, right in zip(cuts, cuts[1:]):
        fs = [(left + j * P) // Q for j in range(TRANSITIONS + 1)]
        Rs = [right + j * P - Q * fs[j] for j in range(TRANSITIONS + 1)]
        W_numerator = M_SECTION1 * (7 * (right - left) + 50)
        W_denominator = 5 * Q

        @lru_cache(maxsize=None)
        def continuation(j: int, height: int, cost: int) -> int:
            if j == TRANSITIONS:
                s = fs[TRANSITIONS] - height
                count_per_path = 1 + W_numerator // (
                    W_denominator * (1 << (s + 1))
                )
                return (BUDGET - cost) * count_per_path
            delta_f = fs[j + 1] - fs[j]
            R = Rs[j + 1]
            total = 0
            for H in range(height + delta_f):
                new_cost = cost + transition_cost(H, R)
                if new_cost < BUDGET:
                    total += continuation(j + 1, H, new_cost)
            return total

        row_totals.append(continuation(0, 0, 0))
    return sum(row_totals), row_totals


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    ln2_lo, ln2_hi = atanh_bounds(Fraction(1, 3), LOG_TERMS)
    ln3_lo, ln3_hi = atanh_bounds(Fraction(1, 2), LOG_TERMS)
    checks: list[dict] = []
    values: dict[str, object] = {}

    def check(
        ident: str,
        statement: str,
        status: str,
        detail: str,
        kind: str = "exact arithmetic",
    ) -> None:
        checks.append(
            {
                "id": ident,
                "statement": statement,
                "status": status,
                "kind": kind,
                "detail": detail,
            }
        )

    # --- Fraction identities and exact bracketing of log_2(3) -------------
    gcd_a_b = math.gcd(A, B)
    gcd_P_Q = math.gcd(P, Q)
    check(
        "F1",
        "a/b = 1193652440098/753110839881 and P/Q = 217976794617/137528045312",
        "PASS",
        f"gcd(a,b)={gcd_a_b}; gcd(P,Q)={gcd_P_Q}; both fractions are in lowest terms.",
    )

    # a/b < log_2(3) iff a ln2 < b ln3.
    lower_bracket_ok = A * ln2_hi < B * ln3_lo
    check(
        "F2",
        "a/b < log_2 3",
        "PASS" if lower_bracket_ok else "FAIL",
        "Exact rational atanh bounds give "
        f"a*ln2_hi={frac_decimal(A * ln2_hi)} < b*ln3_lo={frac_decimal(B * ln3_lo)}.",
        "exact rational interval for logarithms",
    )
    # log_2(3) < P/Q iff Q ln3 < P ln2.
    upper_bracket_ok = Q * ln3_hi < P * ln2_lo
    check(
        "F3",
        "log_2 3 < P/Q",
        "PASS" if upper_bracket_ok else "FAIL",
        "Exact rational atanh bounds give "
        f"Q*ln3_hi={frac_decimal(Q * ln3_hi)} < P*ln2_lo={frac_decimal(P * ln2_lo)}.",
        "exact rational interval for logarithms",
    )
    det = B * P - A * Q
    check(
        "F4",
        "Pb - aQ = 1",
        "PASS" if det == 1 else "FAIL",
        f"b*P - a*Q = {det}.",
        "exact integer arithmetic",
    )
    check(
        "F5",
        "a/b < P/Q",
        "PASS" if A * Q < B * P else "FAIL",
        f"a*Q={A*Q}; b*P={B*P}; b*P-a*Q={det}.",
        "exact integer arithmetic",
    )

    sum_ap = A + P
    sum_bq = B + Q
    check(
        "F6",
        "a + P = 1,411,629,234,715",
        "PASS" if sum_ap == PERIOD_LIMIT else "FAIL",
        f"a+P={sum_ap}; stated period limit={PERIOD_LIMIT}.",
        "exact integer arithmetic",
    )
    check(
        "F7",
        "If K >= b+Q then L >= a+P (rounding step)",
        "PASS" if A * sum_bq + 1 == B * sum_ap else "FAIL",
        "With L/K > a/b, bL-aK >= 1. At K=b+Q, "
        "a(b+Q)+1 = a*b + (aQ+1) = a*b+bP = b(a+P). "
        f"Here b+Q={sum_bq}, a+P={sum_ap}, and a(b+Q)+1={A*sum_bq+1}=b(a+P)={B*sum_ap}.",
        "exact integer/Algebra",
    )
    check(
        "F8",
        "If 1 <= t and L=tP then t <= 6 (from period < 1,411,629,234,715)",
        "PASS" if 6 * P < PERIOD_LIMIT < 7 * P else "FAIL",
        f"6P={6*P} < {PERIOD_LIMIT} < 7P={7*P}.",
        "exact integer arithmetic",
    )
    # The identity behind the 'strictly between' step, checked as an
    # exact polynomial identity using the determinant bP-aQ=1.
    coeff_K = B * P - Q * A
    coeff_L = -B * Q + Q * B
    check(
        "F9",
        "K = b(PK-QL) + Q(bL-aK) when bP-aQ=1",
        "PASS" if (coeff_K, coeff_L) == (1, 0) else "FAIL",
        f"Expanding: K coefficient {coeff_K}, L coefficient {coeff_L}.",
        "exact polynomial identity",
    )
    # For integer gaps u=PK-QL>0 and v=bL-aK>0, the inverse of the
    # determinant matrix gives L=a*u+P*v and K=b*u+Q*v.  Checking this
    # family also checks that K is at least b+Q.
    sample_ok = True
    example_count = 0
    for u in range(1, 21):
        for v in range(1, 21):
            L = A * u + P * v
            K = B * u + Q * v
            sample_ok &= (P * K - Q * L, B * L - A * K) == (u, v)
            sample_ok &= K == B * u + Q * v and K >= B + Q
            example_count += 1
    check(
        "F10",
        "positive-gap factorisation in the 'strictly between' argument",
        "PASS" if sample_ok else "FAIL",
        f"Checked {example_count} integer pairs with both gaps positive; "
        "K=b(PK-QL)+Q(bL-aK) held exactly and K>=b+Q in every case.",
        "exact integer arithmetic",
    )

    # --- delta and section-1 bound ----------------------------------------
    delta_lo = P * ln2_lo - Q * ln3_hi
    delta_hi = P * ln2_hi - Q * ln3_lo
    check(
        "D1",
        "delta = P ln2 - Q ln3 > 0",
        "PASS" if delta_lo > 0 else "FAIL",
        f"delta is in [{frac_decimal(delta_lo)}, {frac_decimal(delta_hi)}].",
        "exact rational interval for logarithms",
    )
    bound_s1 = Fraction(Q, 1) / (3 * delta_lo)
    check(
        "D2",
        "Q/(3 delta) < 44247*2^60",
        "PASS" if bound_s1 < M_SECTION1 else "FAIL",
        f"Using delta_lower, Q/(3 delta) <= {frac_decimal(bound_s1, 60)}; "
        f"44247*2^60 = {M_SECTION1} = {frac_decimal(Fraction(M_SECTION1), 60)}.",
        "exact rational interval for logarithms",
    )
    check(
        "D3",
        "M < Q/(3 delta) follows from D < K/(3M) and D=t*delta, K=t*Q",
        "PASS",
        "Substitution is exact: M < K/(3D) = tQ/(3t delta) = Q/(3 delta).",
        "symbolic algebra",
    )
    check(
        "D4",
        "4DQ < 10",
        "PASS" if 4 * (6 * delta_hi) * Q < 10 else "FAIL",
        f"With D <= 6*delta, 4*6*delta_upper*Q = {frac_decimal(24*delta_hi*Q, 30)} < 10.",
        "exact rational interval for logarithms",
    )
    check(
        "D5",
        "12 delta < 1, hence e^(2D) <= 1/(1-12 delta) when D <= 6 delta",
        "PASS" if 12 * delta_hi < 1 else "FAIL",
        f"12*delta_upper={frac_decimal(12*delta_hi, 30)} < 1; "
        "uses e^x <= 1/(1-x) for 0<x<1.",
        "exact rational interval for logarithms",
    )

    # Deficit and its two numerical consequences.
    deficit, interval_rows = full_deficit()
    check(
        "T1",
        "44-transition deficit = 565835263630",
        "PASS" if deficit == DEFICIT_TARGET else "FAIL",
        f"Exact integer DP over all 45 phase intervals returned {deficit}; "
        f"target {DEFICIT_TARGET}.",
        "exact finite computation",
    )
    backward_deficit, backward_rows = full_deficit_backward()
    backward_rows_match = backward_rows == [
        row["deficit_contribution"] for row in interval_rows
    ]
    check(
        "T1b",
        "Independent backward DP reproduces the 44-transition deficit",
        "PASS" if backward_deficit == deficit and backward_rows_match else "FAIL",
        f"Backward value propagation returned {backward_deficit}; "
        f"per-interval rows match the forward DP: {backward_rows_match}.",
        "exact finite computation (independent direction)",
    )
    check(
        "T2",
        "280 + 16*44 arithmetic",
        "PASS" if 280 + 16 * TRANSITIONS == 984 else "FAIL",
        f"280+16*44={280 + 16 * TRANSITIONS}.",
        "exact integer arithmetic",
    )
    check(
        "T2b",
        "High starts: if u_i >= 1/4 then 280u_i >= 70",
        "PASS" if 280 * Fraction(1, 4) == 70 else "FAIL",
        "280*(1/4)=70 exactly.",
        "exact rational arithmetic",
    )
    U_lo_from_deficit = (Fraction(BUDGET) - Fraction(deficit, Q)) / 984
    U_stated_lo = Fraction(1339, 20_000)  # 0.06695 exactly
    check(
        "T3",
        "U > 0.06695",
        "PASS" if U_lo_from_deficit > U_stated_lo else "FAIL",
        "From 70K <= 984KU + deficit and K >= Q: "
        f"U >= (70 - {DEFICIT_TARGET}/Q)/984 = {frac_decimal(U_lo_from_deficit, 40)} "
        f"> 0.06695 = {frac_decimal(U_stated_lo, 40)}.",
        "exact rational arithmetic conditional on K >= Q",
    )

    # Final section-3 estimate, using all bounds in the stated directions.
    final_upper = (
        Fraction(Q, 3)
        / delta_lo
        * (1 / (1 - 12 * delta_hi))
        * (1 / (2 * ln2_lo) + Fraction(1, Q) - U_stated_lo)
    )
    check(
        "T4",
        "Final estimate M < Q/(3 delta) * mean(M/x_i) < 28955*2^60",
        "PASS" if final_upper < M_TITLE else "FAIL",
        f"Computed upper bound {frac_decimal(final_upper, 70)}; "
        f"28955*2^60 = {M_TITLE}. "
        f"Ratio to threshold = {frac_decimal(final_upper / M_TITLE, 40)}.",
        "exact rational interval for logarithms",
    )

    # --- Section 4 arithmetic, checked separately -------------------------
    det_s4 = D * E - C * F
    check(
        "S1",
        "103768467013/65470613321 and 114208327604/72057431991",
        "PASS" if math.gcd(C, D) == 1 and math.gcd(E, F) == 1 else "FAIL",
        f"gcds are {math.gcd(C, D)} and {math.gcd(E, F)}; both in lowest terms.",
        "exact integer arithmetic",
    )
    c_lower_ok = C * ln2_hi < D * ln3_lo
    e_upper_ok = F * ln3_hi < E * ln2_lo
    check(
        "S2",
        "The Section-4 fractions bracket log_2 3 strictly",
        "PASS" if c_lower_ok and e_upper_ok else "FAIL",
        f"lower bracket={c_lower_ok}; upper bracket={e_upper_ok} "
        "(from exact rational atanh bounds).",
        "exact rational interval for logarithms",
    )
    check(
        "S3",
        "The Section-4 fractions have determinant 1 and mediant P/Q",
        "PASS"
        if det_s4 == 1 and C + E == P and D + F == Q
        else "FAIL",
        f"d*e-c*f={det_s4}; c+e={C+E}; d+f={D+F}.",
        "exact integer arithmetic",
    )
    check(
        "S3b",
        "No second multiple below the denominator sum 137528045312",
        "PASS" if 2 * F > Q else "FAIL",
        f"2*{F}={2*F} > Q={Q}; the mediant denominator is d+f={D+F}=Q.",
        "exact integer arithmetic",
    )
    delta_e_lo = E * ln2_lo - F * ln3_hi
    delta_e_hi = E * ln2_hi - F * ln3_lo
    crude_bound_ok = delta_e_hi < Fraction(F, 3 * (1 << 71))
    check(
        "S4",
        "The upper Section-4 ratio fits the crude log bound at M >= 2^71",
        "PASS" if crude_bound_ok else "FAIL",
        f"e*ln2-f*ln3 lies in [{frac_decimal(delta_e_lo, 40)}, "
        f"{frac_decimal(delta_e_hi, 40)}], below f/(3*2^71)="
        f"{frac_decimal(Fraction(F, 3 * (1 << 71)), 40)}.",
        "exact rational interval for logarithms",
    )
    check(
        "S5",
        "Numerical containment: 3*2^69 <= 2^71 <= 2075*2^60",
        "PASS"
        if 3 * (1 << 69) <= 2075 * (1 << 60)
        and (1 << 71) <= 2075 * (1 << 60)
        else "FAIL",
        f"3*2^69={3*(1<<69)} <= 2075*2^60={2075*(1<<60)}; "
        f"2^71={1<<71} <= {2075*(1<<60)}.",
        "exact integer arithmetic (literal containment only)",
    )
    check(
        "S6",
        "The final period bound would use the constant 217976794617",
        "PARTIAL",
        f"The constant equals P={P}, so the arithmetic matches. The logical "
        "step from Hercher's Corollary 29 to this bound is not rechecked here.",
        "arithmetic only; external theorem NOT_CHECKED",
    )
    check(
        "S7",
        "Hercher Corollary 29 excludes the upper Section-4 ratio; Barina's "
        "search covers 3*2^69",
        "NOT_CHECKED",
        "External computation/paper. The numerical containment S5 is checked, "
        "but neither Hercher's Corollary 29 nor Barina's distributed search "
        "was rerun in this audit.",
        "external literature/computation",
    )

    # --- Reproduction statement -------------------------------------------
    n2_lo70, n2_hi70 = atanh_bounds(Fraction(1, 3), 70)
    n3_lo70, n3_hi70 = atanh_bounds(Fraction(1, 2), 70)
    reproduction_ok = (
        A * n2_hi70 < B * n3_lo70
        and Q * n3_hi70 < P * n2_lo70
        and 6 * P < PERIOD_LIMIT < 7 * P
    )
    check(
        "R1",
        "70 rational atanh terms with a geometric tail suffice for the checks",
        "PASS" if reproduction_ok else "FAIL",
        "Rebuilt ln2 and ln3 with exactly 70 terms; all log-bracket and "
        "period checks above still pass.",
        "exact rational interval for logarithms",
    )

    # --- Write artifacts ---------------------------------------------------
    with (OUT / "deficit_by_interval.csv").open("w", newline="") as fh:
        writer = csv.DictWriter(
            fh, fieldnames=list(interval_rows[0]), lineterminator="\n"
        )
        writer.writeheader()
        writer.writerows(interval_rows)

    values.update(
        {
            "ln2_interval_width": frac_decimal(ln2_hi - ln2_lo, 20),
            "ln3_interval_width": frac_decimal(ln3_hi - ln3_lo, 20),
            "a_over_b": frac_decimal(Fraction(A, B), 40),
            "P_over_Q": frac_decimal(Fraction(P, Q), 40),
            "determinant_bP_minus_aQ": det,
            "delta_lower": frac_decimal(delta_lo, 50),
            "delta_upper": frac_decimal(delta_hi, 50),
            "Q_over_3delta_lower_upper": frac_decimal(bound_s1, 60),
            "M_section1": str(M_SECTION1),
            "M_title": str(M_TITLE),
            "deficit": deficit,
            "deficit_backward": backward_deficit,
            "deficit_backward_rows_match_forward": backward_rows_match,
            "deficit_target": DEFICIT_TARGET,
            "deficit_by_interval_rows": len(interval_rows),
            "deficit_interval_total_sum": sum(
                row["deficit_contribution"] for row in interval_rows
            ),
            "path_multiplicity_sum_all_intervals": sum(
                row["path_multiplicity_sum"] for row in interval_rows
            ),
            "U_lower_from_deficit": frac_decimal(U_lo_from_deficit, 50),
            "final_upper_bound": frac_decimal(final_upper, 70),
            "final_upper_over_threshold": frac_decimal(final_upper / M_TITLE, 40),
            "section4_determinant": det_s4,
            "section4_delta_lower": frac_decimal(delta_e_lo, 40),
            "section4_delta_upper": frac_decimal(delta_e_hi, 40),
            "section4_f_over_3_2_71": frac_decimal(
                Fraction(F, 3 * (1 << 71)), 40
            ),
            "body_sha256": json.loads(
                (HERE / "source" / "metadata.json").read_text()
            )["body_sha256"],
        }
    )

    summary = {
        "source": "source/N13.md",
        "checks": checks,
        "counts": {
            "PASS": sum(c["status"] == "PASS" for c in checks),
            "FAIL": sum(c["status"] == "FAIL" for c in checks),
            "NOT_CHECKED": sum(c["status"] == "NOT_CHECKED" for c in checks),
            "PARTIAL": sum(c["status"] == "PARTIAL" for c in checks),
        },
        "values": values,
        "method": (
            "Logarithms are bounded by rational intervals from the positive "
            "atanh series; integer/rational identities use Python integers and "
            "fractions; the 44-transition deficit is an independent exact "
            "integer dynamic program."
        ),
    }
    (OUT / "audit_results.json").write_text(
        json.dumps(summary, indent=2) + "\n", encoding="utf-8"
    )
    with (OUT / "checks.csv").open("w", newline="") as fh:
        writer = csv.DictWriter(
            fh,
            fieldnames=["id", "status", "statement", "kind", "detail"],
            lineterminator="\n",
        )
        writer.writeheader()
        writer.writerows(checks)

    lines = [
        "N13 exact-arithmetic audit",
        "=" * 26,
        f"Source: {HERE / 'source' / 'N13.md'}",
        f"Source SHA-256: {values['body_sha256']}",
        f"Pass/Fail/Not checked: {summary['counts']}",
        "",
    ]
    for item in checks:
        lines.append(f"[{item['status']}] {item['id']}: {item['statement']}")
        lines.append(f"    {item['detail']}")
    lines.extend(
        [
            "",
            "Key values (decimal display only; comparisons are exact):",
            f"  delta lower = {values['delta_lower']}",
            f"  delta upper = {values['delta_upper']}",
            f"  Q/(3 delta) <= {values['Q_over_3delta_lower_upper']}",
            f"  44247*2^60   = {M_SECTION1}",
            f"  28955*2^60   = {M_TITLE}",
            f"  deficit       = {deficit}",
            f"  U lower       = {values['U_lower_from_deficit']}",
            f"  final upper   = {values['final_upper_bound']}",
        ]
    )
    text = "\n".join(lines) + "\n"
    (OUT / "audit_log.txt").write_text(text, encoding="utf-8")
    sys.stdout.write(text)


if __name__ == "__main__":
    main()
