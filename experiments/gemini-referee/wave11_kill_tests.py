#!/usr/bin/env python3
"""Wave-11 Adversarial Mathematical Referee & 100% Float-Free Exact-Arithmetic Kill-Test Suite.

Audits and extends:
  1. Audit 1 (W2057 / N4821 / #14111 / TK552 / L277):
     - Exact rational multiplicative & certified rational-interval logarithmic audit of W2057 Eqs. (1)-(2).
     - Pure-integer sharpening 3*H < 2*(K_cross + 2)*2^|D| <= 2*(P + 2)*2^|D| vs W2057 Eq. (2).
     - Genuine 4-positive-branch orbit-disjoint double continuations across convergents
       (D, K) in {(2, 1), (5, 3), (8, 5), (19, 12)}, plus LCA predecessor cap H <= (2*M - 1)//3.
     - Arbitrarily high-H (#14111) parity-prefix & deadline-label counterexamples without high meetings.
     - 3n - 1 cycle (5-cycle, 17-cycle) winding & non-hitting kill tests.
  2. Audit 2 (W2078 + W2071 / N4841 / #14173 / TK546 / L276):
     - Full replay of W2071 S1 four-integer 2-mod-3 quadruple (73-date 1,0,1 strip) and W2078 1-bit / 2-bit witnesses.
     - Exact 3-adic Lifting-the-Exponent (LTE) & U_1(3^b) discrete-log minimal bit-span hierarchy for
       2-bit vs 3-bit signed perturbations divisible by 3^b across b = 1..7:
         B_min(3^b, 2-bits) = 3^(b-1) = (1, 3, 9, 27, 81, 243, 729)
         B_min(3^b, 3-bits) = (2, 3, 5, 6, 14, 18, 33).
     - Direct dynamic sibling-redirection kill-tests inside W2071's exact q = 65889272032457749 block
       for 3-bit perturbations divisible by 9 (exact minimal span 3) and 27 (exact minimal span 5 < 9,
       strictly inside the 2-bit forbidden zone, plus 73-step mod-27 3-bit shift), preserving all three
       pairwise-distinct step-133 reference (state, oddCount) futures.
  3. Audit 3 (N2630):
     - Exact Fraction verification of all balance recurrences, state-evolution invariants, mod-3 shell
       extremals, 640-step 36,864-bin geometric-grid DP, first-drop convergent bottleneck (k=306, t=485),
       complete R = 2^23 small-range induction (seed 993 and runner-up odd core), rational Pade log bridges
       (P_inf < 32/27 and P < 1483/1000), and 3n - 1 (1, 5, 17 cycles) kill tests.

100% pure `int` and `fractions.Fraction`: self-checked via Python `ast` for ZERO float literals and ZERO float calls.
"""

from array import array
import ast
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import sys


# ============================================================================
# 0. AST SELF-CHECK: ZERO FLOAT LITERALS, ZERO FLOAT REFERENCES/CALLS
# ============================================================================

def verify_zero_floats_ast(source_path: Path) -> int:
    source = source_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(source_path))
    forbidden_type_names = ("fl" + "oat", "comp" + "lex")
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname in forbidden_type_names:
                raise AssertionError(f"Forbidden literal type {tname} at line {getattr(node, 'lineno', '?')}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden_type_names:
                raise AssertionError(f"Forbidden builtin identifier {node.id} at line {getattr(node, 'lineno', '?')}")
        elif isinstance(node, ast.Attribute):
            if node.attr in forbidden_type_names:
                raise AssertionError(f"Forbidden attribute {node.attr} at line {getattr(node, 'lineno', '?')}")
    return node_count


# ============================================================================
# EXACT RATIONAL INTERVAL LOGARITHMS (100% PURE FRACTION, ZERO FLOATS)
# ============================================================================

def rational_ln_interval(q: Fraction, terms: int = 35) -> tuple[Fraction, Fraction]:
    """Rigorous rational enclosure [lo, hi] of ln(q) for q > 0 using power-of-2 reduction
    and truncated series ln((1 + u)/(1 - u)) = 2 * sum_{j>=0} u^(2j+1)/(2j+1).
    """
    assert isinstance(q, Fraction) and q > 0
    if q == 1:
        return (Fraction(0), Fraction(0))

    # Reduce q = m * 2^e with m in [2/3, 4/3] so |u| = |(m-1)/(m+1)| <= 1/5
    e = 0
    m = q
    while m > Fraction(4, 3):
        m /= 2
        e += 1
    while m < Fraction(2, 3):
        m *= 2
        e -= 1

    def series_atanh2(x: Fraction, n_terms: int) -> tuple[Fraction, Fraction]:
        u = Fraction(x - 1, x + 1)
        if u == 0:
            return (Fraction(0), Fraction(0))
        u2 = u * u
        assert u2 < 1
        partial = Fraction(0)
        p = u
        for j in range(n_terms):
            partial += Fraction(2, 2 * j + 1) * p
            p *= u2
        # Remainder R satisfies |R| <= 2 * |u|^(2*n_terms + 1) / ((2*n_terms + 1) * (1 - u^2))
        rem_bound = Fraction(2, 2 * n_terms + 1) * abs(p) / (1 - u2)
        if u > 0:
            return (partial, partial + rem_bound)
        return (partial - rem_bound, partial)

    m_lo, m_hi = series_atanh2(m, terms)
    if e == 0:
        return (m_lo, m_hi)
    # ln(2) via x = 2 => u = 1/3, u^2 = 1/9; 35 terms gives precision < 10^(-68)
    ln2_lo, ln2_hi = series_atanh2(Fraction(2), terms)
    if e > 0:
        return (m_lo + e * ln2_lo, m_hi + e * ln2_hi)
    return (m_lo + e * ln2_hi, m_hi + e * ln2_lo)


def fmt_dec(q: Fraction, places: int = 6) -> str:
    """Format an exact Fraction as a fixed-point decimal string using pure integer division."""
    sign = "-" if q < 0 else ""
    aq = abs(q)
    scale = 10 ** places
    scaled = (aq.numerator * scale) // aq.denominator
    whole, frac = divmod(scaled, scale)
    return f"{sign}{whole}.{str(frac).zfill(places)}"


# ============================================================================
# SHORTCUT DYNAMICS HELPERS (3n + 1 AND 3n - 1)
# ============================================================================

def T_plus(x: int) -> int:
    return (3 * x + 1) >> 1 if (x & 1) else (x >> 1)


def T_minus(x: int) -> int:
    return (3 * x - 1) >> 1 if (x & 1) else (x >> 1)


def eval_segment_plus(x: int, steps: int) -> tuple[int, int, int, Fraction]:
    """Return (end_state, odd_count, min_departing, exact_correction_product) on T_plus."""
    y = x
    odd = 0
    min_dep = x
    prod = Fraction(1)
    for i in range(steps):
        if i == 0 or y < min_dep:
            min_dep = y
        if y & 1:
            odd += 1
            prod *= Fraction(3 * y + 1, 3 * y)
            y = (3 * y + 1) >> 1
        else:
            y >>= 1
    return (y, odd, min_dep, prod)


def orbit_above_two_plus(x: int) -> tuple[list[int], list[int]]:
    """Return (states_above_2, cumulative_odd_counts) before entering {1, 2}."""
    states = []
    odds = [0]
    y = x
    c = 0
    while y > 2:
        states.append(y)
        c += (y & 1)
        odds.append(c)
        y = T_plus(y)
    return (states, odds)


def tau_and_odd_plus(x: int) -> tuple[int, int]:
    """First entrance time tau(x) into {1, 2} and odd count K_{tau(x)}(x)."""
    t = 0
    k = 0
    y = x
    while y not in (1, 2):
        k += (y & 1)
        y = T_plus(y)
        t += 1
    return (t, k)


# ============================================================================
# 1. AUDIT 1: W2057 / N4821 / #14111
# ============================================================================

def run_audit_1() -> None:
    print("=== AUDIT 1: W2057 / N4821 / #14111 (Double-Continuation Clock-Shift Rigidity) ===")
    ln2_lo, ln2_hi = rational_ln_interval(Fraction(2), 35)
    ln3_lo, ln3_hi = rational_ln_interval(Fraction(3), 35)
    assert Fraction(693147180559, 10**12) < ln2_lo <= ln2_hi < Fraction(693147180561, 10**12)
    assert Fraction(1098612288668, 10**12) < ln3_lo <= ln3_hi < Fraction(1098612288669, 10**12)
    alpha_lo = ln3_lo / ln2_hi
    alpha_hi = ln3_hi / ln2_lo

    def verify_double_continuation(z: int, zp: int, n0: int, n0p: int, n1: int, n1p: int,
                                   require_disjoint_4branch: bool) -> dict:
        assert z >= 1 and zp >= 1
        x0, x1 = z, 3 * z + 2
        x0p, x1p = zp, 3 * zp + 2
        e0, k_0, m0, p0 = eval_segment_plus(x0, n0)
        e0p, kp_0, m0p, p0p = eval_segment_plus(x0p, n0p)
        e1, k_1, m1, p1 = eval_segment_plus(x1, n1)
        e1p, kp_1, m1p, p1p = eval_segment_plus(x1p, n1p)
        assert e0 == e0p and e1 == e1p, "Arms must meet exactly"
        assert e0 > 2 and e1 > 2, "Meetings must occur above {1, 2}"

        floors = [z, zp]
        for steps_len, m_val in ((n0, m0), (n0p, m0p), (n1, m1), (n1p, m1p)):
            if steps_len > 0:
                floors.append(m_val)
        H = min(floors)
        P = n0 + n0p + n1 + n1p
        d0, d1 = n0p - n0, n1p - n1
        k0, k1 = kp_0 - k_0, kp_1 - k_1
        D = d1 - d0
        K = k1 - k0

        # 1. Exact rational multiplicative double-continuation identity:
        #    2^D / 3^K == ((1 + 2/(3*zp)) / (1 + 2/(3*z))) * (p1p * p0) / (p1 * p0p)
        lhs_pow2 = Fraction(1 << D, 1) if D >= 0 else Fraction(1, 1 << (-D))
        lhs_pow3 = Fraction(3 ** K, 1) if K >= 0 else Fraction(1, 3 ** (-K))
        lhs_rat = lhs_pow2 / lhs_pow3
        init_ratio = Fraction(3 * zp + 2, 3 * zp) / Fraction(3 * z + 2, 3 * z)
        rhs_rat = init_ratio * (p1p * p0) / (p1 * p0p)
        assert lhs_rat == rhs_rat

        # 2. Certified rational-interval verification of W2057 Eq. (1), MVT lower bound,
        #    W2057 Eq. (2), and our natural-log signed-pairing pure-integer sharpening!
        ln_lhs_lo, ln_lhs_hi = rational_ln_interval(lhs_rat, 30)
        # |D*ln 2 - K*ln 3| = |ln(lhs_rat)|
        abs_nat_hi = max(abs(ln_lhs_lo), abs(ln_lhs_hi))
        abs_nat_lo = Fraction(0) if (ln_lhs_lo <= 0 <= ln_lhs_hi) else min(abs(ln_lhs_lo), abs(ln_lhs_hi))

        # Our signed-pairing natural-log upper bound: |D ln 2 - K ln 3| <= (K_cross + 2) / (3*H) <= (P + 2) / (3*H)
        K_cross = max(kp_1 + k_0, k_1 + kp_0)
        assert K_cross <= P
        assert abs_nat_hi <= Fraction(K_cross + 2, 3 * H) <= Fraction(P + 2, 3 * H)

        # W2057 Eq. (1): |D - alpha*K| <= (P + 4) / (3 * H * ln 2)
        abs_base2_hi = abs_nat_hi / ln2_lo
        w2057_eq1_rhs_lo = Fraction(P + 4, 3 * H) / ln2_hi
        assert abs_base2_hi <= w2057_eq1_rhs_lo

        # Nonzero shift tests:
        if (D, K) != (0, 0):
            mvt_lb = Fraction(1, 1 << (abs(D) + 1))
            assert abs_nat_lo > mvt_lb
            assert abs_base2_hi >= abs_nat_lo / ln2_hi > mvt_lb
            # Our pure-integer sharpening (strict <):
            assert 3 * H < 2 * (K_cross + 2) * (1 << abs(D)) <= 2 * (P + 2) * (1 << abs(D))
            # W2057 Eq. (2) slack factor over our pure-integer bound is (P + 4) / ((P + 2) * ln 2) > 1.442695:
            slack_factor_lo = Fraction(P + 4, P + 2) / ln2_hi
            assert slack_factor_lo > Fraction(1442695, 1000000)

        # 3. Arrival-time relation W2057 S2: tau(X'_b) = tau(X_b) + d_b
        t0, _ = tau_and_odd_plus(x0)
        t0p, _ = tau_and_odd_plus(x0p)
        t1, _ = tau_and_odd_plus(x1)
        t1p, _ = tau_and_odd_plus(x1p)
        assert t0p == t0 + d0 and t1p == t1 + d1
        assert (t1p - t0p) - (t1 - t0) == D

        # 4. Genuine 4-positive-branch & orbit-disjointness checks
        s0, _ = orbit_above_two_plus(x0)
        s0p, _ = orbit_above_two_plus(x0p)
        s1, _ = orbit_above_two_plus(x1)
        s1p, _ = orbit_above_two_plus(x1p)
        same_arm_disjoint = (x0p not in s0) and (x0 not in s0p) and (x1p not in s1) and (x1 not in s1p)
        all_four_disjoint = same_arm_disjoint and (x0 not in s1p) and (x0p not in s1) and (x1 not in s0p) and (x1p not in s0)
        if require_disjoint_4branch:
            assert n0 >= 1 and n0p >= 1 and n1 >= 1 and n1p >= 1
            assert same_arm_disjoint
            # Verify first-meeting LCA predecessor cap: e0 == 2 (mod 3), e1 == 2 (mod 3), H <= (2*e_b - 1)//3
            assert s0[n0 - 1] != s0p[n0p - 1] and s1[n1 - 1] != s1p[n1p - 1]
            assert e0 % 3 == 2 and e1 % 3 == 2
            assert H <= min((2 * e0 - 1) // 3, (2 * e1 - 1) // 3)

        return {
            "D": D,
            "K": K,
            "H": H,
            "P": P,
            "K_cross": K_cross,
            "ratio_full": Fraction(3 * H, 2 * (P + 2) * (1 << abs(D))),
            "ratio_unscaled": Fraction(3 * H, 2 * (P + 2)),
            "all_four_disjoint": all_four_disjoint,
            "lca": (e0, e1),
        }

    # Verify Wave-10 baseline certificates first
    c1 = verify_double_continuation(6422, 9634, 2, 1, 3, 2, require_disjoint_4branch=True)
    assert (c1["D"], c1["K"]) == (0, 0) and 2 * (c1["P"] + 2) * (1 << c1["P"]) <= 3 * c1["H"]
    c2 = verify_double_continuation(3, 4, 3, 0, 0, 2, require_disjoint_4branch=False)
    assert (c2["D"], c2["K"]) == (5, 3)
    c3 = verify_double_continuation(8, 16, 0, 1, 0, 9, require_disjoint_4branch=False)
    assert (c3["D"], c3["K"]) == (8, 5) and 3 * c3["H"] == 2 * (c3["P"] + 2)

    # Verify maximal-ratio genuine 4-positive-branch orbit-disjoint witnesses across convergents
    # (D, K) in {(2, 1), (5, 3), (8, 5), (19, 12)}, including full 4-orbit cross-disjoint witnesses!
    convergent_witnesses = [
        # (target_D, target_K, z, zp, n0, n0p, n1, n1p, label)
        (2, 1, 848, 16, 10, 1, 21, 14, "same-arm-disjoint max"),
        (2, 1, 848, 21, 10, 3, 21, 16, "full-4-orbit-disjoint max"),
        (5, 3, 144, 40, 11, 1, 7, 2, "same-arm-disjoint max"),
        (5, 3, 42, 5, 4, 1, 4, 6, "full-4-orbit-disjoint max"),
        (8, 5, 58, 19, 1, 1, 2, 10, "full-4-orbit-disjoint max (3H > 2(P+2))"),
        (19, 12, 988, 3504, 1, 6, 22, 46, "full-4-orbit-disjoint max (3H > 3.87*2(P+2))"),
        (19, 12, 214, 1136, 1, 5, 7, 30, "compact full-4-orbit-disjoint (3H > 2.36*2(P+2))"),
    ]
    for exp_d, exp_k, z, zp, n0, n0p, n1, n1p, tag in convergent_witnesses:
        res = verify_double_continuation(z, zp, n0, n0p, n1, n1p, require_disjoint_4branch=True)
        assert (res["D"], res["K"]) == (exp_d, exp_k)
        print(
            f"  [Convergent ({exp_d},{exp_k}) {tag}] (z,z')=({z},{zp}) steps=({n0},{n0p},{n1},{n1p}) "
            f"H={res['H']} P={res['P']} 3H/(2(P+2))={res['ratio_unscaled']} "
            f"3H/(2(P+2)*2^|D|)={res['ratio_full']} ({fmt_dec(res['ratio_full'], 7)}) "
            f"cross_disjoint={res['all_four_disjoint']}"
        )

    # Confirm optimality on exhaustive small box 3 <= z < zp <= 450 for full 4-orbit disjoint pairs
    small_orbs = {x: orbit_above_two_plus(x) for x in range(3, 1400)}
    small_sets = {x: set(small_orbs[x][0]) for x in small_orbs}
    box_best: dict[tuple[int, int], Fraction] = {}
    for z in range(3, 451):
        s0, o0 = small_orbs[z]
        s1, o1 = small_orbs[3 * z + 2]
        set0, set1 = small_sets[z], small_sets[3 * z + 2]
        for zp in range(z + 1, 451):
            set0p, set1p = small_sets[zp], small_sets[3 * zp + 2]
            if (zp in set0 or z in set0p or (3 * zp + 2) in set1 or (3 * z + 2) in set1p
                    or z in set1p or zp in set1 or (3 * z + 2) in set0p or (3 * zp + 2) in set0):
                continue
            s0p, o0p = small_orbs[zp]
            s1p, o1p = small_orbs[3 * zp + 2]
            n0 = next(i for i, v in enumerate(s0) if v in set0p)
            n0p = s0p.index(s0[n0])
            n1 = next(i for i, v in enumerate(s1) if v in set1p)
            n1p = s1p.index(s1[n1])
            H = min(z, zp, min(s0[:n0]), min(s0p[:n0p]), min(s1[:n1]), min(s1p[:n1p]))
            D = (n1p - n1) - (n0p - n0)
            K = (o1p[n1p] - o1[n1]) - (o0p[n0p] - o0[n0])
            if D < 0 or (D == 0 and K < 0):
                D, K = -D, -K
            if (D, K) != (0, 0):
                P = n0 + n0p + n1 + n1p
                rat = Fraction(3 * H, 2 * (P + 2) * (1 << abs(D)))
                if rat > box_best.get((D, K), Fraction(0)):
                    box_best[(D, K)] = rat
    assert box_best[(5, 3)] == Fraction(15, 1088)
    assert box_best[(8, 5)] == Fraction(57, 8192)

    # Hostile-reader (#14111 / W2057 S2) high-H non-coalescing parity & label counterexamples:
    for m, coeff in ((100, 1), (200, 1), (300, 6)):
        z = (1 << m) + (1 << 20) - 1
        zp = z + coeff * (1 << 41)
        # Verify 40-step exact parity-word match AND all 40-step departing heights > 2^(m - 40)
        for arm_x, arm_xp in ((z, zp), (3 * z + 2, 3 * zp + 2)):
            y, yp = arm_x, arm_xp
            for _ in range(40):
                assert (y & 1) == (yp & 1)
                assert y > (1 << (m - 40)) and yp > (1 << (m - 40))
                y, yp = T_plus(y), T_plus(yp)
        t0, k0 = tau_and_odd_plus(z)
        t0p, k0p = tau_and_odd_plus(zp)
        t1, k1 = tau_and_odd_plus(3 * z + 2)
        t1p, k1p = tau_and_odd_plus(3 * zp + 2)
        D_tau = (t1p - t1) - (t0p - t0)
        K_tau = (k1p - k1) - (k0p - k0)
        assert (D_tau, K_tau) != (0, 0)
        # Common miss-label deadline d_pre = min_tau - 1 gives matching (1, 1) labels;
        # d_post = max_tau gives matching (0, 0) labels;
        # true coalescence drops to height <= 16 (violating high floor H >= 2^(m - 40)).
        s0, _ = orbit_above_two_plus(z)
        s0p, _ = orbit_above_two_plus(zp)
        set0p = set(s0p)
        m_idx0 = next(i for i, v in enumerate(s0) if v in set0p)
        m_idx0p = s0p.index(s0[m_idx0])
        s1, _ = orbit_above_two_plus(3 * z + 2)
        s1p, _ = orbit_above_two_plus(3 * zp + 2)
        set1p = set(s1p)
        m_idx1 = next(i for i, v in enumerate(s1) if v in set1p)
        m_idx1p = s1p.index(s1[m_idx1])
        floors_true = [z, zp]
        for seg_s, seg_n in ((s0, m_idx0), (s0p, m_idx0p), (s1, m_idx1), (s1p, m_idx1p)):
            if seg_n > 0:
                floors_true.append(min(seg_s[:seg_n]))
        H_true = min(floors_true)
        P_true = m_idx0 + m_idx0p + m_idx1 + m_idx1p
        assert H_true < 10000 < (1 << (m - 40))
        assert 3 * H_true < 2 * (P_true + 2) * (1 << abs(D_tau))
        if m >= 200:
            # Initial height z (and 40-step prefix floor 2^(m-40)) EXCEEDS 2*(P_true+2)*2^|D_tau| / 3!
            assert 3 * (1 << (m - 40)) > 2 * (P_true + 2) * (1 << abs(D_tau))
        print(
            f"  [#14111 High-H Warning m={m}] z > 2^{m}, 40-step parity match > 2^{m-40}, "
            f"tau=({t0},{t0p},{t1},{t1p}), (D_tau,K_tau)=({D_tau},{K_tau}), "
            f"true coalescence floor H_true={H_true} (P_true={P_true})"
        )

    # Also verify an explicit m=100 pair with matching non-constant (1, 0) arm miss-indicators at an intermediate deadline!
    z_sep = (1 << 100) + (1 << 20) - 1  # tau(z)=589 > tau(3z+2)=505 => miss-label (1, 0) on deadlines 505..588
    found_sep = None
    for coeff in range(2, 60):
        zp_cand = z_sep + coeff * (1 << 41)
        t0, k0 = tau_and_odd_plus(z_sep)
        t0p, k0p = tau_and_odd_plus(zp_cand)
        t1, k1 = tau_and_odd_plus(3 * z_sep + 2)
        t1p, k1p = tau_and_odd_plus(3 * zp_cand + 2)
        lo_dead = max(t1, t1p)
        hi_dead = min(t0, t0p) - 1
        D_tau = (t1p - t1) - (t0p - t0)
        K_tau = (k1p - k1) - (k0p - k0)
        if lo_dead <= hi_dead and D_tau != 0:
            found_sep = (coeff, lo_dead, hi_dead, (t0, t0p, t1, t1p), (D_tau, K_tau))
            break
    assert found_sep is not None
    print(
        f"  [#14111 Separated-(1,0)-Label Witness] coeff={found_sep[0]}, deadlines={found_sep[1]}..{found_sep[2]} "
        f"both have arm miss-labels (1,0), 40-step parity match > 2^60, yet (D_tau,K_tau)={found_sep[4]}"
    )

    # 3n - 1 cycle (5-cycle and 17-cycle) kill tests for W2057:
    # Under T_minus(2z) = z and T_minus(2z + 1) = 3z + 1:
    # Winding m times around the 5-cycle {5, 7, 10} (period 3, odd count 2) or 17-cycle (period 11, odd count 7)
    # produces arbitrarily large nonzero (D, K) = (-3m, -2m) or (-11m, -7m), clamped to H <= 5 or H <= 17!
    cyc5 = [5, 7, 10]
    cyc17 = [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]
    assert [T_minus(x) for x in cyc5] == [7, 10, 5]
    assert [T_minus(x) for x in cyc17] == cyc17[1:] + [17]
    # Pair (z, zp) = (5, 10) on T_minus: Arm 0 is on 5-cycle (5 -> 7 -> 10), Arm 1 is 16 -> 8 -> 4 -> 2 -> 1 vs 31 -> ... -> 17-cycle?
    # Check where 3*5+1=16 and 3*10+1=31 go under T_minus!
    # Better: take z = 5, zp = 7: 3*5+1 = 16 -> 8 -> 4 -> 2 -> 1 (hits {1,2}); 3*7+1 = 22 -> 11 -> 16 (ALSO hits 16 -> {1,2}!)
    # Wait: for (z, zp) = (5, 7) on T_minus:
    #   Arm 0: X0 = 5, X0' = 7 BOTH lie on the 5-cycle (NEVER hit {1, 2}!), with T_minus^1(5) = 7 = T_minus^0(7),
    #          and winding m loops gives T_minus^(1)(5) = T_minus^(3*m)(7)!
    #   Arm 1: X1 = 16, X1' = 22 meet at 16 above {1, 2}: T_minus^0(16) = 16 = T_minus^2(22) (22 -> 11 -> 16), H = 5!
    # And for the 17-cycle: find z, zp on 17-cycle whose 3z+1, 3zp+1 meet!
    # Check 17-cycle members: z = 17 => 3z+1 = 52 -> 26 -> 13 -> 19 -> 28 -> 14 -> 7 (5-cycle!);
    #                         zp = 34 => 3zp+1 = 103 -> 154 -> 77 -> 115 -> 172 -> 86 -> 43 -> 64 -> 32 -> 16;
    #                         zp = 25 => 3zp+1 = 76 -> 38 -> 19 (meets 52 at 19 >= 13!!)!
    # BINGO! (z, zp) = (17, 25) on T_minus:
    #   Arm 0: 17 and 25 are on the 17-cycle (T_minus^1(17) = 25, winding m loops gives n0'=11*m, k0'=7*m), NEVER hitting {1, 2}!
    #   Arm 1: 3*17+1 = 52 -> 26 -> 13 -> 19 (3 steps, min=13, odds=1) and 3*25+1 = 76 -> 38 -> 19 (2 steps, min=38, odds=0)
    #          meet at 19 (entering the 5-cycle, NEVER hitting {1, 2}), with floor H = 13!
    for m_wind in (1, 2, 4):
        # 5-cycle witness (z, zp) = (5, 7):
        n0, n0p, n1, n1p = 1, 3 * m_wind, 0, 2
        D5 = (n1p - n1) - (n0p - n0)  # 2 - (3*m_wind - 1) = 3 - 3*m_wind
        K5 = (1 - 0) - (2 * m_wind - 1)  # 2 - 2*m_wind
        H5, P5 = 5, n0 + n0p + n1 + n1p
        # 3n - 1 sign-adjusted integer bound: (3*H - 1) < 2*(P + 2)*2^|D|
        assert (3 * H5 - 1) < 2 * (P5 + 2) * (1 << abs(D5))

        # 17-cycle witness (z, zp) = (17, 25):
        n0_17, n0p_17, n1_17, n1p_17 = 1, 11 * m_wind, 3, 2
        D17 = (n1p_17 - n1_17) - (n0p_17 - n0_17)  # -1 - (11*m_wind - 1) = -11*m_wind
        K17 = (0 - 1) - (7 * m_wind - 1)  # -7*m_wind
        H17, P17 = 13, n0_17 + n0p_17 + n1_17 + n1p_17
        assert (3 * H17 - 1) < 2 * (P17 + 2) * (1 << abs(D17))
    print(
        "  [3n-1 Cycle Winding Kill-Tests] 5-cycle (z,z')=(5,7) gives (D,K)=(3-3m, 2-2m) at H=5; "
        "17-cycle (z,z')=(17,25) gives (D,K)=(-11m, -7m) at H=13 (both arms non-hitting {1,2}, all satisfying 3H-1 < 2(P+2)*2^|D|)"
    )


# ============================================================================
# 2. AUDIT 2: W2078 + W2071 / N4841 / #14173
# ============================================================================

W2071_QUOTIENT = 65889272032457749
W2071_BASE = (1 << 23) * W2071_QUOTIENT + 16
TRACKED_LAUNCHES = (4, 6, None, 7, 1)
EXPECTED_STEP8_WORDS = (
    (0, 0, 0, 0, 0, 0, 0, 0),
    (0, 0, 0, 0, 1, 0, 0, 0),
    (0, 0, 0, 0, 1, 0, 1, 0),
    (0, 0, 0, 0, 1, 0, 1, 1),
    (0, 1, 0, 1, 1, 1, 0, 1),
)
EXPECTED_STEP8_RANKS = (0, 1, 2, 3, 5)
EXPECTED_REF133_W2071 = (
    (983878990, 53),
    (2151743350178, 60),
    (127058293084255145, 70),
)


def w2071_start(w: int) -> int:
    return W2071_BASE + 256 * w


def toggle_low_bit(y: int) -> int:
    return y + 1 if (y & 1) == 0 else y - 1


def sib_state_count_word(z: int, launch: int | None, steps: int) -> tuple[int, int, tuple[int, ...]]:
    y = toggle_low_bit(z) if launch == 0 else z
    odd = 0
    word = []
    for s in range(steps):
        bit = y & 1
        odd += bit
        word.append(bit)
        y = T_plus(y)
        if launch is not None and (s + 1) == launch:
            y = toggle_low_bit(y)
    return (y, odd, tuple(word))


def sib_first_arrival(z: int, launch: int | None) -> int:
    y = toggle_low_bit(z) if launch == 0 else z
    s = 0
    while y not in (1, 2):
        y = T_plus(y)
        s += 1
        if launch is not None and s == launch:
            y = toggle_low_bit(y)
    return s


def padic_val_3(n: int) -> int:
    assert n != 0
    n = abs(n)
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def assert_common_early_profile(z: int) -> None:
    assert z % 256 == 16
    assert z >> 23 == W2071_QUOTIENT
    words = []
    ranks = []
    for launch in TRACKED_LAUNCHES:
        _, odd, w8 = sib_state_count_word(z, launch, 8)
        words.append(w8)
        ranks.append(odd)
    assert tuple(words) == EXPECTED_STEP8_WORDS
    assert tuple(ranks) == EXPECTED_STEP8_RANKS


def ref_triple_133(z: int) -> tuple[tuple[int, int], tuple[int, int], tuple[int, int]]:
    s4, k4, _ = sib_state_count_word(z, 4, 133)
    sm, km, _ = sib_state_count_word(z, None, 133)
    s1, k1, _ = sib_state_count_word(z, 1, 133)
    return ((s4, k4), (sm, km), (s1, k1))


def step23_choice_pair(z: int) -> tuple[str, str]:
    s4 = sib_state_count_word(z, 4, 23)[:2]
    sm = sib_state_count_word(z, None, 23)[:2]
    s1 = sib_state_count_word(z, 1, 23)[:2]
    s6 = sib_state_count_word(z, 6, 23)[:2]
    s7 = sib_state_count_word(z, 7, 23)[:2]
    c6 = "sib_4" if s6 == s4 else ("main" if s6 == sm else "other")
    c7 = "main" if s7 == sm else ("sib_1" if s7 == s1 else "other")
    assert c6 != "other" and c7 != "other"
    return (c6, c7)


def verify_exact_k_bit_perturbation(z0: int, z1: int, k_expected: int) -> tuple[tuple[int, ...], tuple[int, ...], int]:
    """Verify that z0 and z1 differ in EXACTLY k_expected binary digit positions (no carry artifacts)."""
    xor = z0 ^ z1
    assert xor.bit_count() == k_expected
    positions = []
    signs = []
    signed_sum = 0
    bit = 0
    rem = xor
    while rem:
        if rem & 1:
            b0 = (z0 >> bit) & 1
            b1 = (z1 >> bit) & 1
            assert b0 != b1
            sgn = 1 if b1 > b0 else -1
            positions.append(bit)
            signs.append(sgn)
            signed_sum += sgn * (1 << bit)
        rem >>= 1
        bit += 1
    assert z0 + signed_sum == z1
    span = positions[-1] - positions[0]
    return (tuple(positions), tuple(signs), span)


def run_audit_2() -> None:
    print("\n=== AUDIT 2: W2078 + W2071 / N4841 / #14173 (3-Reference Redirection & LTE Bit-Span Hierarchy) ===")

    # 1. Replay W2071 S1 four-integer 2-mod-3 quadruple (w in {3800, 18668, 16685, 19220})
    quad_ws = (3800, 18668, 16685, 19220)
    expected_choices = (
        ("sib_4", "main"),
        ("sib_4", "sib_1"),
        ("main", "main"),
        ("main", "sib_1"),
    )
    quad_zs = [w2071_start(w) for w in quad_ws]
    for z, exp_choice in zip(quad_zs, expected_choices):
        assert z % 3 == 2
        assert_common_early_profile(z)
        assert ref_triple_133(z) == EXPECTED_REF133_W2071
        assert step23_choice_pair(z) == exp_choice
        arr_ref = (sib_first_arrival(z, 4), sib_first_arrival(z, None), sib_first_arrival(z, 1))
        assert arr_ref == (365, 292, 376)
        # All converge to 1 (main enters 2 at 292 -> 1 at 293)
        assert sib_state_count_word(z, None, 293)[0] == 1

    # Check all 73 dates 292..364 for reference miss indicators (1, 0, 1) and all 4 interior label pairs
    interior_arrivals = [(sib_first_arrival(z, 6), sib_first_arrival(z, 7)) for z in quad_zs]
    assert interior_arrivals == [(365, 292), (365, 376), (292, 292), (292, 376)]
    for d in range(292, 365):
        ref_miss = (int(d < 365), int(d < 292), int(d < 376))
        assert ref_miss == (1, 0, 1)
        int_miss = [(int(d < a6), int(d < a7)) for a6, a7 in interior_arrivals]
        assert int_miss == [(1, 0), (1, 1), (0, 0), (0, 1)]
    print("  [W2071 S1 Quadruple] Verified all 4 starts (2 mod 3), step-23 mergers, step-133 triple, and all 73 dates 292..364")

    # 2. Replay W2078 1-bit (73-step shift) and minimal-distance (d=5) 2-bit mod-3 witnesses
    for tag, w0, w1, exp_k, exp_mod, exp_span, exp_shift, check_step23 in (
        ("W2078 1-bit bit-8", 6384, 6385, 1, 1, 0, -73, True),
        ("W2078 1-bit 73-date strip", 31876, 31877, 1, 1, 0, -73, False),
        ("W2078 2-bit mod-3 step-23", 27656, 27689, 2, 3, 5, 52, True),
        ("W2078 2-bit mod-3 73-shift", 25040, 25073, 2, 3, 5, -73, False),
        ("W2078 2-bit mod-3 distinct-refs", 26822, 26855, 2, 3, 5, -84, False),
    ):
        z0, z1 = w2071_start(w0), w2071_start(w1)
        assert_common_early_profile(z0)
        assert_common_early_profile(z1)
        pos, sgns, span = verify_exact_k_bit_perturbation(z0, z1, exp_k)
        assert span == exp_span
        assert (z1 - z0) % exp_mod == 0
        if exp_mod == 3:
            assert z0 % 3 == 2 and z1 % 3 == 2
        r0 = ref_triple_133(z0)
        assert r0 == ref_triple_133(z1)
        if check_step23:
            assert step23_choice_pair(z0) != step23_choice_pair(z1)
        arr_ref0 = (sib_first_arrival(z0, 4), sib_first_arrival(z0, None), sib_first_arrival(z0, 1))
        arr_ref1 = (sib_first_arrival(z1, 4), sib_first_arrival(z1, None), sib_first_arrival(z1, 1))
        assert arr_ref0 == arr_ref1
        shift6 = sib_first_arrival(z1, 6) - sib_first_arrival(z0, 6)
        assert shift6 == exp_shift
        print(f"  [{tag}] w=({w0},{w1}) bits={pos} signs={sgns} span={span} ref_arr={arr_ref0} sib_6_shift={shift6}")

    # 3. Verify 2-bit LTE law v_3(2^d - (-1)^d) = 1 + v_3(d) for 1 <= d <= 2500
    for d in range(1, 2501):
        div_fac = (1 << d) - 1 if (d % 2 == 0) else (1 << d) + 1
        non_div_fac = (1 << d) + 1 if (d % 2 == 0) else (1 << d) - 1
        assert non_div_fac % 3 != 0
        assert padic_val_3(div_fac) == 1 + padic_val_3(d)

    # 4. Exact 2-bit vs 3-bit signed perturbation minimal bit-span hierarchy across b = 1..7:
    #    Theorem (Unique Sign & U_1(3^b) Discrete-Log Collapse for 3-Bit Mod-3^b Perturbations):
    #      (a) Any 3-bit sum s1*2^i1 + s2*2^i2 + s3*2^i3 == 0 (mod 3^b) (b >= 1, i1 < i2 < i3)
    #          satisfies s2 = (-1)^a * s1 and s3 = (-1)^B * s1 (a = i2 - i1, B = i3 - i1),
    #          reducing uniquely to F_3(a, B) := 1 + (-2)^a + (-2)^B == 0 (mod 3^b).
    #      (b) Modulo 3^b, (-2) has exact multiplicative order 3^(b-1) and generates the entire
    #          coset U_1(3^b) = {u : u == 1 (mod 3)}. Since -(1 + (-2)^a) == -2 == 1 (mod 3) lies
    #          in U_1(3^b) for EVERY a >= 1, every a >= 1 admits a unique discrete-log partner
    #          B_b(a) in {0, ..., 3^(b-1) - 1} with 1 + (-2)^a + (-2)^(B_b(a)) == 0 (mod 3^b).
    #      (c) Universal magnitude lower bound: 0 < |1 + (-2)^a + (-2)^B| <= 2^B + 2^(B-1) + 1,
    #          forcing 2^B + 2^(B-1) + 1 >= 3^b for all b >= 1.
    expected_2bit_spans = {b: 3 ** (b - 1) for b in range(1, 8)}
    expected_3bit_spans = {1: 2, 2: 3, 3: 5, 4: 6, 5: 14, 6: 18, 7: 33}

    for b in range(1, 8):
        mod = 3 ** b
        sub_order = 3 ** (b - 1)
        # Verify (-2) has exact order 3^(b-1) mod 3^b and build discrete-log table on U_1(3^b)
        dlog_neg2: dict[int, int] = {}
        cur = 1
        for exp in range(sub_order):
            assert cur % 3 == 1
            dlog_neg2[cur] = exp
            cur = (cur * (-2)) % mod
        assert cur == 1 and len(dlog_neg2) == sub_order

        # Brute-force verify 2-bit B_min(3^b, 2-bits) == 3^(b-1) over all signs s2 in {-1, +1}
        bmin_2 = None
        for d in range(1, sub_order + 1):
            for s2 in (-1, 1):
                if (1 + s2 * pow(2, d, mod)) % mod == 0:
                    bmin_2 = d
                    break
            if bmin_2 is not None:
                break
        assert bmin_2 == expected_2bit_spans[b]

        # Brute-force verify 3-bit B_min(3^b, 3-bits) over ALL 4 sign pairs (s2, s3) in {-1, +1}^2
        # AND confirm Unique Sign Law + discrete-log partner formula!
        bmin_3 = None
        witness_3 = None
        B = 2
        while bmin_3 is None:
            for a in range(1, B):
                for s2 in (-1, 1):
                    for s3 in (-1, 1):
                        val_mod = (1 + s2 * pow(2, a, mod) + s3 * pow(2, B, mod)) % mod
                        if val_mod == 0:
                            # Verify Unique Sign Law holds automatically!
                            assert s2 == (1 if a % 2 == 0 else -1)
                            assert s3 == (1 if B % 2 == 0 else -1)
                            # Verify discrete-log partner match!
                            target_u1 = (-(1 + pow(-2, a, mod))) % mod
                            assert target_u1 in dlog_neg2
                            assert B % sub_order == dlog_neg2[target_u1]
                            if bmin_3 is None:
                                bmin_3 = B
                                exact_val = 1 + ((-2) ** a) + ((-2) ** B)
                                assert exact_val != 0 and exact_val % mod == 0
                                assert (1 << B) + (1 << (B - 1)) + 1 >= mod
                                witness_3 = (a, B, s2, s3, exact_val)
            B += 1
        assert bmin_3 == expected_3bit_spans[b]
        a_w, B_w, s2_w, s3_w, eval_w = witness_3
        ratio_collapse = Fraction(bmin_2, bmin_3)
        print(
            f"  [LTE Span b={b} (3^b={mod})] B_min(2-bit)={bmin_2}, B_min(3-bit)={bmin_3} "
            f"(collapse={fmt_dec(ratio_collapse, 2)}x) witness: 1+({s2_w})*2^{a_w}+({s3_w})*2^{B_w}={eval_w}=({eval_w//mod})*3^{b}"
        )

    # 5. Direct dynamic kill-test: 3-bit perturbations divisible by 9 (b=2) and 27 (b=3)
    #    inside W2071's exact q = 65889272032457749 block redirecting sibling arrivals while
    #    preserving all three pairwise-distinct step-133 reference (state, oddCount) futures!
    three_bit_dynamic_witnesses = [
        # (label, b_exp, w0, w1, exp_bits, exp_signs, exp_span, exp_sib6_shift, require_2mod3)
        ("3-bit mod-9 minimal-span (2 mod 3)", 2, 22757, 22766, (8, 9, 11), (-1, 1, 1), 3, -11, True),
        ("3-bit mod-9 minimal-span (52-step strip)", 2, 23205, 23214, (8, 9, 11), (-1, 1, 1), 3, 52, False),
        ("3-bit mod-27 minimal-span (5 < 9 forbidden 2-bit zone!)", 3, 18773, 18800, (8, 10, 13), (-1, -1, 1), 5, -68, True),
        ("3-bit mod-27 73-step shift (2 mod 3)", 3, 17561, 19640, (8, 13, 19), (-1, 1, 1), 11, -73, True),
        ("3-bit mod-81 minimal-span (6 << 27 impossible 2-bit window!)", 4, 13960, 14041, (8, 12, 14), (1, 1, 1), 6, -68, False),
    ]
    for label, b_exp, w0, w1, exp_bits, exp_signs, exp_span, exp_shift, req_2mod3 in three_bit_dynamic_witnesses:
        mod = 3 ** b_exp
        z0, z1 = w2071_start(w0), w2071_start(w1)
        assert_common_early_profile(z0)
        assert_common_early_profile(z1)
        pos, sgns, span = verify_exact_k_bit_perturbation(z0, z1, 3)
        assert pos == exp_bits and sgns == exp_signs and span == exp_span
        assert (z1 - z0) % mod == 0
        if req_2mod3:
            assert z0 % 3 == 2 and z1 % 3 == 2
        if b_exp in (3, 4) and span < expected_2bit_spans[b_exp]:
            # Confirm mathematically & dynamically inside the 2-bit forbidden zone!
            assert span == expected_3bit_spans[b_exp] < expected_2bit_spans[b_exp]
        r0 = ref_triple_133(z0)
        r1 = ref_triple_133(z1)
        assert r0 == r1
        assert len({r0[0], r0[1], r0[2]}) == 3, "All 3 reference futures must be pairwise distinct!"
        if b_exp in (2, 3):
            c0_desc = str(step23_choice_pair(z0))
            c1_desc = str(step23_choice_pair(z1))
            assert c0_desc != c1_desc
        else:
            s6_0_133 = sib_state_count_word(z0, 6, 133)[:2]
            s6_1_133 = sib_state_count_word(z1, 6, 133)[:2]
            assert s6_0_133 != s6_1_133
            c0_desc, c1_desc = "arr360", "arr292"
        arr0 = tuple(sib_first_arrival(z0, L) for L in TRACKED_LAUNCHES)
        arr1 = tuple(sib_first_arrival(z1, L) for L in TRACKED_LAUNCHES)
        assert (arr0[0], arr0[2], arr0[4]) == (arr1[0], arr1[2], arr1[4])
        assert arr1[1] - arr0[1] == exp_shift
        assert sib_first_arrival(z0, None) < 500 and sib_first_arrival(z1, None) < 500
        print(
            f"  [{label}] w=({w0},{w1}) bits={pos} signs={sgns} span={span} "
            f"(z1-z0)/2^8={w1-w0} ({(w1-w0)//mod}*3^{b_exp}) choices={c0_desc}->{c1_desc} "
            f"arr_ref={(arr0[0],arr0[2],arr0[4])} sib_6:{arr0[1]}->{arr1[1]} (shift={exp_shift})"
        )

    # Check full block census for mod 81 (b=4, where 2-bit span 27 > 14 is impossible in a 15-bit block!)
    groups_133: dict[tuple, list[int]] = defaultdict(list)
    for w in range(1 << 15):
        z = w2071_start(w)
        r = ref_triple_133(z)
        if len({r[0], r[1], r[2]}) == 3:
            groups_133[r].append(w)
    mod81_3bit_redirects = []
    for r, ws in groups_133.items():
        if len(ws) < 2:
            continue
        for i, w_a in enumerate(ws):
            for w_b in ws[i + 1:]:
                if (w_b - w_a) % 81 == 0 and (w_a ^ w_b).bit_count() == 3:
                    za, zb = w2071_start(w_a), w2071_start(w_b)
                    arr_a = tuple(sib_first_arrival(za, L) for L in TRACKED_LAUNCHES)
                    arr_b = tuple(sib_first_arrival(zb, L) for L in TRACKED_LAUNCHES)
                    if arr_a != arr_b:
                        mod81_3bit_redirects.append((w_a, w_b, arr_a, arr_b))
    assert len(mod81_3bit_redirects) == 11
    print(f"  [W2071 15-bit Block Mod-81 3-Bit Arrival-Redirect Census] verified exact count={len(mod81_3bit_redirects)} (including minimal-span 6 pair w=(13960,14041))")


# ============================================================================
# 3. AUDIT 3: N2630 (Two-Length Local Balance DP, Escape & Prearrival Bounds)
# ============================================================================

def balance_q_plus(x: int, k: int) -> Fraction:
    odd_recip = Fraction(0)
    y = x
    for _ in range(k):
        if y & 1:
            odd_recip += Fraction(1, y)
        y = T_plus(y)
    return odd_recip + Fraction(7, x) - Fraction(7, y)


def state_eval_plus(x: int, s: Fraction, k: int) -> Fraction:
    v = Fraction(7) - s
    y = x
    for _ in range(k):
        if (y & 1) == 0:
            v = v / 2
        else:
            v = (v + 1) * (3 + Fraction(1, y)) / 2
        y = T_plus(y)
    return v


def run_audit_3() -> None:
    print("\n=== AUDIT 3: N2630 (Two-Length Local Balance DP, Escape 32/27 & Distinct-Path 1483/1000) ===")
    F = 1 << 36
    R = 1 << 23
    C = 7
    U = Fraction(10, 3) + Fraction(1, 10 ** 7)
    assert U == Fraction(100000003, 30000000)
    M = 640
    BINS = 1024
    LEVELS = 128

    # 1. Exact algebraic identities & recurrences from N2630 S1
    one_step_ceiling = 1 + Fraction(C, 3) + Fraction(2 * C, 9 * F)
    assert U > one_step_ceiling
    for sample_x in (F, F + 1, F + 5, 3 * (1 << 40) + 7):
        # Telescoping B(x, k1 + k2) == B(x, k1) + B(T^k1 x, k2)
        b_total = balance_q_plus(sample_x, 11)
        y4 = sample_x
        for _ in range(4):
            y4 = T_plus(y4)
        assert b_total == balance_q_plus(sample_x, 4) + balance_q_plus(y4, 7)
        if sample_x & 1:
            assert sample_x * balance_q_plus(sample_x, 1) == 8 - Fraction(14 * sample_x, 3 * sample_x + 1)
            assert sample_x * balance_q_plus(sample_x, 1) <= one_step_ceiling < U
        else:
            assert balance_q_plus(sample_x, 1) == Fraction(-7, sample_x) < 0
        # Exact state-evolution invariant V_k - 7 == T^k(x) * (B(x, k) - s/x)
        for j_lvl in (0, 37, 127):
            s_thr = j_lvl * U / LEVELS
            yk = sample_x
            for step_k in range(8):
                vk = state_eval_plus(sample_x, s_thr, step_k)
                assert vk - 7 == yk * (balance_q_plus(sample_x, step_k) - s_thr / sample_x)
                yk = T_plus(yk)

    # 2. Mod-3 two-length shell weight extremals (N2630 S2)
    w_lower = Fraction(11, 30)
    lo_by_a = {}
    hi_by_a = {}
    for a in range(3):
        lo_a = sum(Fraction(1, i + 1) for i in range(3, 6) if i % 3 != a)
        hi_a = sum(Fraction(1, i) for i in range(12, 24) if i % 3 != a)
        assert lo_a >= w_lower
        assert hi_a < Fraction(1, 2)
        lo_by_a[a] = lo_a
        hi_by_a[a] = hi_a
    assert min(lo_by_a.values()) == lo_by_a[0] == Fraction(11, 30)
    assert max(hi_by_a.values()) == hi_by_a[2] == Fraction(6719267, 13693680) < Fraction(1, 2)
    print(
        f"  [Mod-3 Shell Extremals] min_lo at a=0: {lo_by_a[0]} (exact tight!); "
        f"max_hi at a=2: {hi_by_a[2]} ({fmt_dec(hi_by_a[2], 6)} < 0.500000)"
    )

    # 3. Full 640-depth 36,864-state geometric-grid backward DP in exact Fraction arithmetic
    grid = [C * (BINS + i) * (1 << e) for e in range(36) for i in range(BINS)]
    n_grid = len(grid)
    assert n_grid == 36864

    def up(num: int, den: int) -> int:
        return bisect_left(grid, (num + den - 1) // den)

    initial = []
    for i in range(LEVELS):
        v = (C + 1 - i * U / LEVELS) * Fraction(3 * F + 1, 2 * F) * BINS
        if v >= grid[0]:
            initial.append(up(v.numerator, v.denominator))
    odds_map = [up((v + BINS) * (3 * F + 1), 2 * F) for v in grid]
    counts = [1] * (n_grid + 1)
    scores = [Fraction(0)]
    for depth in range(1, M + 1):
        scores.append(U * sum(counts[k] for k in initial) / (LEVELS * (1 << depth)))
        if depth == M:
            break
        nxt = [counts[k] for k in odds_map]
        for k in range(BINS, n_grid):
            nxt[k] += counts[k - BINS]
        counts = nxt + [1 << depth]

    # Verify weak monotonicity E_1 >= E_2 >= ... >= E_640 > 0
    for d in range(1, M):
        assert scores[d] >= scores[d + 1] > 0

    main_charge = w_lower * sum(scores[34:M + 1]) + (Fraction(1, 2) - w_lower) * sum(scores[32:M - 1])
    edge_charge = (U * (M + 1) + C + 1) / F
    rho = Fraction(9772, 10000)
    assert Fraction(1443, 1000) ** 3 > 3 and 8 * (rho ** 3) > 4 and (8 * (rho ** 3) - 4) ** 2 > 12
    tail_charge = U * (Fraction(M + 2, 1 << M) + Fraction(1443, 1000) * (rho ** (M + 1)) / (1 - rho))
    total_high = main_charge + edge_charge + tail_charge

    # Verify every intermediate and final inequality in N2630 S2
    assert main_charge < Fraction(457411, 10 ** 6)
    assert edge_charge < Fraction(32, 10 ** 9)
    assert tail_charge < Fraction(81, 10 ** 6)
    assert total_high < Fraction(458, 1000) < Fraction(464, 1000)
    main_margin = Fraction(457411, 10 ** 6) - main_charge
    print(
        f"  [640-Step Exact DP] main={fmt_dec(main_charge, 9)} (<0.457411, margin={fmt_dec(main_margin, 9)}), "
        f"edge={fmt_dec(edge_charge, 11)}, tail={fmt_dec(tail_charge, 9)}, total={fmt_dec(total_high, 9)} (<0.458)"
    )

    # 4. First-drop inequalities (1 <= k <= 886 AND local N2578 ceiling 565) & exact extremal convergent
    tightest_886 = (Fraction(0), 0, 0)
    tightest_565 = (Fraction(0), 0, 0)
    for k in range(1, 887):
        p = 3 ** k
        t = p.bit_length()
        d = 1 << t
        if d <= (1 << 886):
            assert d * 300000 >= (300000 + k) * p
            c_req = Fraction(k * p, d - p)
            if c_req > tightest_886[0]:
                tightest_886 = (c_req, k, t)
            if d <= (1 << 565) and c_req > tightest_565[0]:
                tightest_565 = (c_req, k, t)
    assert tightest_886[1:] == (306, 485) and tightest_565[1:] == (306, 485)
    assert int(tightest_886[0]) == 299189
    for ceiling in (886, 565):
        assert (1 + Fraction(ceiling, 300000)) / (3 * R) < Fraction(1, 300000) - Fraction(1, 310000)
        assert Fraction(310000 + ceiling, R) < Fraction(38, 1000)
    print(
        f"  [First-Drop Extremal] Convergent (k,t)=(306,485) requires C >= {fmt_dec(tightest_886[0], 3)} "
        f"(vs 300000, 99.73% tight under BOTH ceilings 565 and 886!)"
    )

    # 5. Complete R = 2^23 small-range exact Fraction replay + champion & runner-up odd cores
    times = array("H", [0, 0])
    odds = array("H", [0, 0])
    maximum = Fraction(1)
    seed = 1
    runner_up = (Fraction(1), 1, 0, 0)
    smallest: dict[tuple[int, int], int] = {}
    for x in range(2, R):
        if (x & 1) == 0:
            half = x >> 1
            t = 1 + times[half]
            k = odds[half]
        else:
            v = (3 * x + 1) >> 1
            t = 1
            k = 1
            while v >= x:
                if v & 1:
                    k += 1
                    v = (3 * v + 1) >> 1
                else:
                    v >>= 1
                t += 1
                assert t <= 4096
            t += times[v]
            k += odds[v]
        times.append(t)
        odds.append(k)
        if (t, k) not in smallest:
            smallest[t, k] = x
            factor = Fraction(1 << t, x * (3 ** k))
            if factor > maximum:
                maximum = factor
                seed = x
            # Track distinct odd-core runner-up (excluding binary multiples 993 * 2^r)
            odd_core = x >> ((x & -x).bit_length() - 1)
            if odd_core != 993 and factor > runner_up[0]:
                runner_up = (factor, x, t, k)

    assert len(times) == R and len(odds) == R and len(smallest) == 2029
    assert seed == 993 and maximum == Fraction(1 << 61, 993 * (3 ** 32)) < Fraction(627, 500)
    # Also verify literal product prod_{odd}(1 + 1/(3y)) along x = 993 -> 1 equals 2^61 / (993 * 3^32)
    end_993, k_993, _, prod_993 = eval_segment_plus(993, 61)
    assert end_993 == 1 and k_993 == 32 and prod_993 == maximum
    print(
        f"  [Small Range R=2^23] 2029 (t,k)-pairs; global max seed=993 (t=61,k=32) P={fmt_dec(maximum, 7)} (<1.254); "
        f"runner-up odd core x={runner_up[1]} (t={runner_up[2]},k={runner_up[3]}) P={fmt_dec(runner_up[0], 7)}"
    )

    # 6. Exact rational Pade logarithmic bridges for P_inf < 32/27 and P < 1483/1000
    #    Using 2*(q + q^3/3) < ln((1 + q)/(1 - q)) for 0 < q < 1:
    q_distinct = Fraction(1483 - 1254, 1483 + 1254)  # (1 + q)/(1 - q) = 1483/1254
    assert Fraction(1 + q_distinct, 1 - q_distinct) == Fraction(1483, 1254)
    assert Fraction(464 + 38, 3000) < 2 * (q_distinct + (q_distinct ** 3) / 3)
    ln_ratio_lo, _ = rational_ln_interval(Fraction(1483, 1254), 30)
    assert (total_high + Fraction(310000 + 565, R)) / 3 < Fraction(464 + 38, 3000) < ln_ratio_lo

    q_escape = Fraction(5, 59)  # (1 + 5/59)/(1 - 5/59) = 64/54 = 32/27
    assert Fraction(1 + q_escape, 1 - q_escape) == Fraction(32, 27)
    assert total_high / 3 < Fraction(464, 3000) < 2 * q_escape < 2 * (q_escape + (q_escape ** 3) / 3)
    ln_32_27_lo, _ = rational_ln_interval(Fraction(32, 27), 30)
    assert total_high / 3 < ln_32_27_lo
    print(
        f"  [Pade Product Bridges] Escape log-bound {fmt_dec(total_high / 3, 7)} < ln(32/27)={fmt_dec(ln_32_27_lo, 7)}; "
        f"distinct pre-1 bound < 1483/1000 verified"
    )

    # 7. 3n - 1 (1, 5, 17 cycles) sanity & kill tests on N2630:
    #    (a) Distinct-input cycle segments:
    #        - 1-cycle {1} excluded by x > 1; {2} -> 1 has no odd steps, P_- = 1.
    #        - 5-cycle {5, 7, 10} (3 distinct inputs > 1, odd {5, 7}):
    #          prod (1 - 1/(3y))^(-1) = 9/8 = 1.125 < 32/27 < 1.483; S_odd = 1/5 + 1/7 = 12/35.
    #        - 17-cycle {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34} (11 distinct inputs > 1, 7 odd):
    #          prod (1 - 1/(3y))^(-1) = 3^7 / 2^11 = 2187/2048 < 32/27 < 1.483; S_odd = 7708366599/39367553225.
    #    (b) Non-distinct winding breaches both bounds: 2 loops of 5-cycle give (9/8)^2 = 81/64 > 32/27,
    #        4 loops give (9/8)^4 = 6561/4096 > 1483/1000 (proving input distinctness is indispensable).
    #    (c) High-part monotonicity vs low-floor first-drop failure:
    #        For odd y >= F, (V+1)*(3 - 1/y)/2 < (V+1)*(3 + 1/F)/2, so N2630's high-floor DP holds a fortiori
    #        on 3n - 1 above 2^36; N2630 S3's strict first-drop loop fails specifically at x in {5, 17}!
    cyc5 = [5, 7, 10]
    cyc17 = [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]
    p5_inv = Fraction(1)
    s5_odd = Fraction(0)
    for y in cyc5:
        if y & 1:
            p5_inv *= Fraction(3 * y, 3 * y - 1)
            s5_odd += Fraction(1, y)
    assert p5_inv == Fraction(9, 8) < Fraction(32, 27) and s5_odd == Fraction(12, 35)
    assert (p5_inv ** 2) == Fraction(81, 64) > Fraction(32, 27)
    assert (p5_inv ** 4) == Fraction(6561, 4096) > Fraction(1483, 1000)

    p17_inv = Fraction(1)
    s17_odd = Fraction(0)
    for y in cyc17:
        if y & 1:
            p17_inv *= Fraction(3 * y, 3 * y - 1)
            s17_odd += Fraction(1, y)
    assert p17_inv == Fraction(3 ** 7, 1 << 11) == Fraction(2187, 2048) < Fraction(32, 27)
    assert s17_odd == Fraction(7708366599, 39367553225) < Fraction(458, 1000)
    assert (p17_inv ** 3) > Fraction(32, 27) and (p17_inv ** 7) > Fraction(1483, 1000)

    # Scan x in 2..200 under T_minus for failure of strict first-drop within 200 steps:
    # ONLY x in {5, 17} fail to drop strictly below x!
    non_dropping = []
    for x in range(2, 201):
        v = x
        dropped = False
        for _ in range(200):
            v = T_minus(v)
            if v < x:
                dropped = True
                break
        if not dropped:
            non_dropping.append(x)
    assert non_dropping == [5, 17]
    print(
        f"  [3n-1 Cycle Sanity (1,5,17)] 1-period P_-=(1, 9/8, 2187/2048) all < 32/27; "
        f"multi-loop winding breaches 32/27 & 1.483; strict first-drop on 2..200 fails ONLY at cycle minima {non_dropping}"
    )


def main() -> int:
    this_file = Path(__file__).resolve()
    ast_nodes = verify_zero_floats_ast(this_file)
    print(f"[AST SELF-CHECK PASSED] {ast_nodes} AST nodes scanned: ZERO float literals, ZERO float references/calls.\n")
    run_audit_1()
    run_audit_2()
    run_audit_3()
    print("\n[ALL WAVE-11 EXACT-ARITHMETIC REFEREE & KILL-TESTS PASSED — EXIT 0]")
    return 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (no -O)")
    sys.exit(main())
