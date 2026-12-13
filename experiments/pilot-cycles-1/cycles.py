#!/usr/bin/env python3
"""Audit the arithmetic behind Collatz cycle-period claim C08.

This script does not attempt to prove the Collatz conjecture.  It checks the
continued-fraction / Farey-neighbour arithmetic that converts two literature
inputs into the stated period bound:

  input 1 (verification): every positive integer below 2**71 reaches 1, so a
          nontrivial cycle has minimum m >= 2**71;
  input 2 (Hercher 2023, Corollary 29 as reported): a nontrivial cycle of the
          shortcut map has k >= 137,500,000,000 odd elements.

The exact rational part is deliberately separated from those inputs.  The
only decimal use is to locate the continued fraction and to display errors;
all certificate comparisons are exact fractions/integers.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import json

getcontext().prec = 250

TARGET_PERIOD = 217_976_794_617
HERC_ODD = 137_500_000_000
VERIFICATION_LOG2 = 71
ALPHA = Decimal(3).ln() / Decimal(2).ln()


def continued_fraction(x, count):
    terms = []
    y = x
    for _ in range(count):
        a = int(y)
        terms.append(a)
        rem = y - a
        if rem == 0:
            break
        y = 1 / rem
    return terms


def convergents(terms):
    out = []
    p0, p1 = 0, 1
    q0, q1 = 1, 0
    for a in terms:
        p = a * p1 + p0
        q = a * q1 + q0
        out.append((p, q))
        p0, p1 = p1, p
        q0, q1 = q1, q
    return out


def egcd(x, y):
    if y == 0:
        return x, 1, 0
    g, s, t = egcd(y, x % y)
    return g, t, s - (x // y) * t


def frac_str(p, q):
    return f"{p}/{q}"


def farey_neighbours(terms, convs, limit, alpha):
    """Neighbours of alpha in the Farey sequence of order `limit`.

    Uses the last-semiconvergent construction from the continued fraction.
    Returned fractions are exact integers; decimal alpha only decides which of
    the two is on which side.
    """
    n = max(i for i, (p, q) in enumerate(convs) if q <= limit)
    pn, qn = convs[n]
    pp, qp = convs[n - 1]
    t = (limit - qp) // qn
    assert t >= 1
    other = (t * pn + pp, t * qn + qp)
    if Decimal(pn) / Decimal(qn) < alpha:
        return (pn, qn), other
    return other, (pn, qn)


def largest_solution_le(limit, a, b, s, t, D):
    """Largest q <= limit for b*p - a*q = D, with b*s + a*t = 1.

    General solution: p = D*s + a*n, q = -D*t + b*n.
    """
    q0 = -D * t
    n = (limit - q0) // b
    return D * s + a * n, q0 + b * n, n


def main():
    terms = continued_fraction(ALPHA, 32)
    convs = convergents(terms)

    # Locate the target convergent.
    target_idx = None
    for i, (p, q) in enumerate(convs):
        if p == TARGET_PERIOD:
            target_idx = i
            break
    assert target_idx is not None, "target numerator not found among convergents"
    target_p, target_q = convs[target_idx]
    prev_p, prev_q = convs[target_idx - 1]

    # Evidence order.  These are high-precision decimal signs, not formal
    # interval-arithmetic proofs of log2(3).
    assert Decimal(prev_p) / Decimal(prev_q) < ALPHA < Decimal(target_p) / Decimal(target_q)

    # Basic exact convergent identities.
    convergent_det = target_p * prev_q - prev_p * target_q
    assert abs(convergent_det) == 1

    alpha_err_target = Decimal(target_p) / Decimal(target_q) - ALPHA
    alpha_err_prev = Decimal(prev_p) / Decimal(prev_q) - ALPHA

    # Farey neighbours of alpha for denominator bound HERC_ODD.
    (a, b), (c, d) = farey_neighbours(terms, convs, HERC_ODD, ALPHA)
    assert c * b - a * d == 1, "Farey determinant is not 1"
    assert b <= HERC_ODD and d <= HERC_ODD
    assert b + d == target_q, "Farey denominators do not sum to target denominator"
    assert a + c == target_p, "Farey numerators do not sum to target numerator"
    assert Decimal(a) / Decimal(b) < ALPHA < Decimal(c) / Decimal(d)

    # The same pair must be adjacent at order N = target_q - 1.  More
    # importantly, determinant 1 implies no fraction lies strictly between
    # them with denominator less than b+d = target_q.
    farey_at_N = farey_neighbours(terms, convs, target_q - 1, ALPHA)
    assert farey_at_N == ((a, b), (c, d))

    lower_err = Decimal(a) / Decimal(b) - ALPHA
    upper_err = Decimal(c) / Decimal(d) - ALPHA
    mediant_err = Decimal(target_p) / Decimal(target_q) - ALPHA

    # If p < TARGET_PERIOD and p/q > alpha, then q <= target_q - 1 = N.
    # This high-precision check gives the exact finite endpoint used below.
    max_k = int((Decimal(TARGET_PERIOD - 1) / ALPHA))
    N = target_q - 1
    assert max_k == N, f"max k from p/alpha is {max_k}, expected {N}"

    # Exact Farey/determinant certificate for q in [HERC_ODD, N].
    # Since L and U are adjacent in the Farey sequence of order N, any
    # p/q > alpha with q <= N is > U.  Put D = p*b - a*q >= 1.
    # The general solution for fixed D is scanned to find the first D for
    # which a q in [HERC_ODD,N] and p < TARGET_PERIOD is possible.
    g, s, t = egcd(b, a)
    assert g == 1 and b * s + a * t == 1

    first_feasible = None
    checked = []
    for D in range(1, 100_000):
        p, q, n = largest_solution_le(N, a, b, s, t, D)
        assert p * b - a * q == D
        assert q <= N and q + b > N
        if q >= HERC_ODD and p < TARGET_PERIOD:
            first_feasible = (D, p, q, n)
            break
        checked.append((D, p, q))
    assert first_feasible is not None
    D0, cand_p, cand_q, cand_n = first_feasible
    assert cand_p * b - a * cand_q == D0
    assert HERC_ODD <= cand_q <= N and cand_p < TARGET_PERIOD

    # Distances of the candidate from the two Farey neighbours.
    cand_above_L = Fraction(cand_p, cand_q) - Fraction(a, b)
    cand_above_U = Fraction(cand_p, cand_q) - Fraction(c, d)
    assert cand_above_L == Fraction(D0, cand_q * b)
    assert cand_above_U == Fraction(D0 * d - cand_q, cand_q * b * d)
    assert cand_above_L > cand_above_U > 0
    assert cand_above_U == Fraction(463, 1100930862188384774699)

    # Uniform exact lower bound for p/q - U over EVERY p<P, q in [Q,N].
    # For D >= D0 and q <= N:
    #   p/q - U = D/(q*b) - (U-L) >= D0/(N*b) - 1/(b*d).
    gap_lower_uniform = Fraction(D0, N * b) - Fraction(1, b * d)
    cycle_gap_upper = Fraction(1, 3 * 2 ** VERIFICATION_LOG2)
    assert gap_lower_uniform > cycle_gap_upper
    # Also record the exact reason the first D after D0 cannot beat the bound.
    next_D_over_q_minus_candidate = Fraction(D0 + 1, N) - Fraction(D0, cand_q)
    assert next_D_over_q_minus_candidate > 0

    # A naive ceil(alpha * K) using only the rounded Hercher bound.
    naive_rounding = int(ALPHA * HERC_ODD) + 1
    at_target_denominator = int(ALPHA * target_q) + 1

    result = {
        "precision_decimal_digits": getcontext().prec,
        "alpha_log2_3": str(ALPHA),
        "continued_fraction_terms_prefix": terms,
        "target_convergent_index": target_idx,
        "target_fraction": frac_str(target_p, target_q),
        "target_decimal_error": str(alpha_err_target),
        "previous_convergent": frac_str(prev_p, prev_q),
        "previous_convergent_decimal_error": str(alpha_err_prev),
        "convergent_determinant": convergent_det,
        "farey_denominator_limit": HERC_ODD,
        "farey_lower": frac_str(a, b),
        "farey_lower_decimal_error": str(lower_err),
        "farey_upper": frac_str(c, d),
        "farey_upper_decimal_error": str(upper_err),
        "farey_determinant_cb_minus_ad": c * b - a * d,
        "farey_denominator_sum": b + d,
        "farey_numerator_sum": a + c,
        "same_neighbours_at_order_N": True,
        "mediant_fraction": frac_str(target_p, target_q),
        "mediant_decimal_error": str(mediant_err),
        "max_k_for_smaller_period": max_k,
        "determinant_certificate": {
            "D0": D0,
            "checked_determinants_before_feasible": len(checked),
            "all_checked_determinants_have_no_q_in_range": all(
                not (qq >= HERC_ODD and pp < TARGET_PERIOD)
                for (_, pp, qq) in checked
            ),
            "candidate_fraction": frac_str(cand_p, cand_q),
            "candidate_determinant": cand_p * b - a * cand_q,
            "candidate_q_minus_Q": cand_q - HERC_ODD,
            "candidate_above_L": str(cand_above_L),
            "candidate_above_U": str(cand_above_U),
            "candidate_above_U_decimal": str(
                Decimal(cand_p) / Decimal(cand_q) - Decimal(c) / Decimal(d)
            ),
            "candidate_above_alpha_decimal": str(
                Decimal(cand_p) / Decimal(cand_q) - ALPHA
            ),
            "candidate_n": cand_n,
            "gap_lower_uniform": str(gap_lower_uniform),
            "gap_lower_uniform_decimal": str(
                Decimal(gap_lower_uniform.numerator)
                / Decimal(gap_lower_uniform.denominator)
            ),
            "next_D_over_q_minus_candidate": str(next_D_over_q_minus_candidate),
        },
        "cycle_product_inequality_upper_bound": str(cycle_gap_upper),
        "cycle_product_inequality_upper_decimal": str(
            Decimal(1) / Decimal(3 * 2 ** VERIFICATION_LOG2)
        ),
        "uniform_lower_bound_exceeds_cycle_upper": (
            gap_lower_uniform > cycle_gap_upper
        ),
        "naive_ceil_alpha_times_Hercher_bound": naive_rounding,
        "naive_shortfall_vs_target": TARGET_PERIOD - naive_rounding,
        "ceil_alpha_times_convergent_denominator": at_target_denominator,
        "target_attains_ceil_alpha_times_convergent_denominator": (
            at_target_denominator == TARGET_PERIOD
        ),
    }

    print(json.dumps(result, indent=2))

    print("\nEXACT INEQUALITY CHECKS")
    print(f"  alpha = log2(3) ~ {ALPHA}")
    print(f"  continued fraction terms: {terms}")
    print(f"  target convergent [{target_idx}]: {target_p}/{target_q}")
    print(f"  target convergent - alpha ~ {alpha_err_target:.12E}")
    print(f"  previous convergent [{target_idx-1}]: {prev_p}/{prev_q}")
    print(f"  previous convergent - alpha ~ {alpha_err_prev:.12E}")
    print(f"  determinant p_{target_idx}*q_{target_idx-1} - p_{target_idx-1}*q_{target_idx} = {convergent_det}")
    print(f"  denominator bound Q = {HERC_ODD}")
    print(f"  Farey lower L = {a}/{b}  (L-alpha ~ {lower_err:.12E})")
    print(f"  Farey upper U = {c}/{d}  (U-alpha ~ {upper_err:.12E})")
    print(f"  det(L,U) = c*b - a*d = {c*b - a*d}")
    print(f"  b+d = {b+d} = target denominator")
    print(f"  a+c = {a+c} = target numerator")
    print(f"  N = target denominator - 1 = {N}")
    print(f"  candidate for first excluded period: {cand_p}/{cand_q}")
    print(f"  candidate determinant D0 = p_c*b - a*q_c = {D0}")
    print(f"  checked {len(checked)} smaller determinants; none had q in [Q,N], p<P")
    print(f"  candidate above L = D0/(q_c*b) = {cand_above_L} ~ {float(cand_above_L):.7E}")
    print(f"  candidate above U = {cand_above_U} ~ {float(cand_above_U):.7E}")
    print(f"  uniform lower bound for every possible gap = {gap_lower_uniform}")
    print(f"    = D0/(N*b) - 1/(b*d) ~ {float(gap_lower_uniform):.7E}")
    print(f"  cycle inequality upper bound 1/(3*2^71) = {cycle_gap_upper}")
    print(f"    ~ {float(cycle_gap_upper):.7E}")
    print(f"  exact certificate: {gap_lower_uniform} > {cycle_gap_upper}")
    print(f"  next determinant comparison: (D0+1)/N - D0/q_c = {next_D_over_q_minus_candidate} > 0")
    print(f"  naive ceil(alpha*{HERC_ODD}) = {naive_rounding}")
    print(f"  shortfall from target = {TARGET_PERIOD - naive_rounding}")
    print(f"  ceil(alpha*{target_q}) = {at_target_denominator}")

    with open("experiments/pilot-cycles-1/cycles_results.json", "w", encoding="utf-8") as f:
        json.dump(result, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
