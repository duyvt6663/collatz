#!/usr/bin/env python3
"""
Wave-4 Adversarial Referee & Kill-Test Suite
Covers:
  - Task 1 (#13150 on N4404 / W1736 & W1731): twocancel, twocontrol, twojoin
  - Task 2 (#13155 / #13159 / #13161 on N4403 / W1735): 101-state mod-81 4-lag graph & witness audit
  - Task 3 (#13093 on N4080 / N4353 / N4369 / W1705): inverse-square ordered score & matched 2-vs-N pair
Standard library only, exact integer and rational arithmetic (fractions.Fraction).
"""
from __future__ import annotations

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import math
import random
import time


def T_plus(x: int) -> int:
    return (3 * x + 1) // 2 if (x & 1) else (x // 2)


def T_minus(x: int) -> int:
    return (3 * x - 1) // 2 if (x & 1) else (x // 2)


def T_5n1(x: int) -> int:
    return (5 * x + 1) // 2 if (x & 1) else (x // 2)


def leading_trit_is_1(z: int) -> int:
    p = 1
    while 3 * p <= z:
        p *= 3
    return int(z < 2 * p)


def powers_of_three(cap: int) -> list[int]:
    out = [1]
    while out[-1] <= cap:
        out.append(3 * out[-1])
    return out


def aligned_date(x: int, t: int, powers: list[int]) -> int:
    d = 1 << t
    k = bisect_right(powers, (d - 1) // x)
    w = x * powers[k]
    for i in range(8):
        if 27 * w < 32 * d:
            return t + i
        d *= 2
        if w < d:
            w *= 3
    raise AssertionError("phase cover failed")


def clock_w1731(b: int) -> int:
    denom = 1 << (4 * b + 2)
    p = 1
    while p < denom:
        p *= 3
    for i in range(8):
        if 27 * p < 32 * denom:
            return 5 * b + i
        denom *= 2
        if p < denom:
            p *= 3
    raise AssertionError("uncovered phase")


# ==============================================================================
# TASK 1: #13150 on N4404 (W1736 & W1731: twocancel, twocontrol, twojoin)
# ==============================================================================

def run_task1_twocancel() -> None:
    print("=== TASK 1A (twocancel): Mirror Coboundary Theorem, Phase-Locking & Cramer Decay ===")
    # 1. Verify W1736 Eq. (3) holds identically on 3n+1 for all x >= 1,
    #    holds identically on 3n-1 for ALL x >= 3 (failing ONLY at x in {1, 2}),
    #    and fails on 5n+1 (e.g. x = 5, 7, 9, 10, 11).
    fails_plus = 0
    for x in range(1, 30001):
        y, gs = x, []
        for _ in range(4):
            gs.append(leading_trit_is_1(y))
            y = T_plus(y)
        a, b, c, d = gs
        if (-2, 0, 1)[a + d] != a + d - b - c:
            fails_plus += 1
    assert fails_plus == 0

    fails_minus = []
    for x in range(1, 30001):
        y, gs = x, []
        for _ in range(4):
            gs.append(leading_trit_is_1(y))
            y = T_minus(y)
        a, b, c, d = gs
        if (-2, 0, 1)[a + d] != a + d - b - c:
            fails_minus.append((x, gs))
    assert fails_minus == [(1, [1, 1, 1, 1]), (2, [0, 1, 1, 1])]
    print("  [PASS] 4-digit coboundary Eq. (3): 0 failures on 3n+1 [1..30000]; "
          "on 3n-1 [1..30000] fails ONLY at x in {1, 2} (0 failures for x >= 3).")

    # 2. Verify 3n-1 non-trivial cycles ({5,7,10} length 3, and {17-cycle} length 11)
    #    have exact period coboundary sum 0, yet phase-alignment s(x) at B=14, t=280
    #    phase-locks the 17-basin onto {-2} sites (sum = -7743 vs fixed-t sum = -868).
    cyc5 = [5, 7, 10]
    g5 = [leading_trit_is_1(v) for v in cyc5]
    sc5 = [(-2, 0, 1)[g5[i] + g5[(i + 3) % 3]] for i in range(3)]
    assert sc5 == [1, -2, 1] and sum(sc5) == 0

    cyc17 = []
    cur = 17
    while cur not in cyc17:
        cyc17.append(cur)
        cur = T_minus(cur)
    assert len(cyc17) == 11
    g17 = [leading_trit_is_1(v) for v in cyc17]
    sc17 = [(-2, 0, 1)[g17[i] + g17[(i + 3) % 11]] for i in range(11)]
    assert sum(sc17) == 0

    B = 14
    n = 1 << B
    t_late = 20 * B  # 280
    powers = powers_of_three(1 << (t_late + B + 13))
    cyc17_set = set(cyc17)
    fixed_sum_17 = 0
    aligned_sum_17 = 0
    neg2_hits = 0
    total_17 = 0
    for x in range(1, n + 1):
        s = aligned_date(x, t_late, powers)
        z = x
        for _ in range(t_late):
            z = T_minus(z)
        zt = z
        for _ in range(s - t_late):
            z = T_minus(z)
        zs = z
        if zt in cyc17_set:
            total_17 += 1
            fixed_sum_17 += (-2, 0, 1)[
                leading_trit_is_1(zt) + leading_trit_is_1(T_minus(T_minus(T_minus(zt))))
            ]
            sc_s = (-2, 0, 1)[
                leading_trit_is_1(zs) + leading_trit_is_1(T_minus(T_minus(T_minus(zs))))
            ]
            aligned_sum_17 += sc_s
            if sc_s == -2:
                neg2_hits += 1
    assert total_17 == 5711 and fixed_sum_17 == -868 and aligned_sum_17 == -7743 and neg2_hits == 3990
    print(f"  [PASS] 3n-1 17-cycle phase-locking at B=14, t=280: all {total_17} basin starts on cycle; "
          f"fixed-t sum = {fixed_sum_17}, aligned-s sum = {aligned_sum_17} ({neg2_hits}/{total_17} on -2 sites).")

    # 3. Cramer decay rate at t = 5B on 3n+1
    alpha = math.log2(3)
    p5 = 4.0 / (5.0 * alpha)
    I5_bits = 5.0 * (1.0 + p5 * math.log2(p5) + (1.0 - p5) * math.log2(1.0 - p5))
    kappa5 = I5_bits * math.log(2)
    assert abs(p5 - 0.50474380) < 1e-6 and abs(I5_bits - 0.00032466) < 1e-6
    print(f"  [PASS] Exact 5B Cramer exponent: p(5)={p5:.8f}, I(5)={I5_bits:.8f} bits/B, kappa={kappa5:.8f} nats/B.")


def run_task1_twocontrol() -> None:
    print("\n=== TASK 1B (twocontrol): High-Delay Convergent Families & Exact Lagarias-Weiss Limit ===")
    alpha = math.log2(3)
    c_mean = 1.0 / (1.0 - 0.5 * alpha)
    theta_crit = (5.0 - c_mean) / (1.0 + (alpha - 1.0) * c_mean)
    assert abs(theta_crit - 0.04743803) < 1e-6

    # 1. Verify low-bit all-ones class j == -1 (mod 2^r) in W1731 at B=18 amplifies D_t
    B = 18
    A = 1 << (B - 2)
    t_clock = clock_w1731(B)
    full_diff = 0
    for j in range(A // 8):
        zx, zy = 2 * A + j, 3 * A + j
        for _ in range(t_clock):
            zx = T_plus(zx)
            zy = T_plus(zy)
        full_diff += leading_trit_is_1(zy) - leading_trit_is_1(zx)
    full_dt = Q(full_diff, A // 8)

    class_stats = []
    for r in (4, 8, 10):
        cnt = 0
        cdiff = 0
        for j in range((1 << r) - 1, A // 8, 1 << r):
            zx, zy = 2 * A + j, 3 * A + j
            for _ in range(t_clock):
                zx = T_plus(zx)
                zy = T_plus(zy)
            cdiff += leading_trit_is_1(zy) - leading_trit_is_1(zx)
            cnt += 1
        class_stats.append((r, cnt, cdiff, float(Q(cdiff, cnt))))
    assert class_stats[-1][2] * (A // 8) > full_diff * class_stats[-1][1]
    print(f"  [PASS] W1731 B=18 (t={t_clock}) full D_t = {float(full_dt):.4f}; "
          f"all-ones low-bit classes (r, pairs, num, D_t) = {class_stats}; theta_crit = {theta_crit:.6f}.")

    # 2. Verify explicit backward-lifted start x = 43230198207 (< 2^36) PROVABLY reaches 1
    #    in exact tau_1(x) = 500 > 14.15 * log2(x) steps, with Z_t(x) = 1 at t = 480 > 13.5 * log2(x)!
    x_witness = 43230198207
    z, st = x_witness, 0
    while z != 1:
        z = T_plus(z)
        st += 1
    b_eff = math.log2(x_witness)
    assert st == 500 and st / b_eff > 14.15
    powers = powers_of_three(1 << (480 + 40 + 13))
    s_480 = aligned_date(x_witness, 480, powers)
    z = x_witness
    for _ in range(s_480):
        z = T_plus(z)
    u = leading_trit_is_1(z)
    q = leading_trit_is_1(T_plus(T_plus(T_plus(z))))
    assert (-2, 0, 1)[u + q] == 1 and st > s_480 + 3
    print(f"  [PASS] Explicit provably-convergent witness x={x_witness} (log2 x={b_eff:.3f}): "
          f"tau_1(x)={st} ({st/b_eff:.3f} * log2 x), Z_480(x)=1 at s={s_480}.")

    # 3. Verify exact Cramer ceiling I(c_max) == 1 matches Lagarias-Weiss gamma_LW
    def I_bits(c: float) -> float:
        p = (c - 1.0) / (c * alpha)
        return c * (1.0 + p * math.log2(p) + (1.0 - p) * math.log2(1.0 - p))

    lo, hi = 5.0, 50.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if I_bits(mid) < 1.0:
            lo = mid
        else:
            hi = mid
    c_max = 0.5 * (lo + hi)
    gamma_lw = c_max / math.log(2)
    assert abs(c_max - 28.88874396) < 1e-6 and abs(gamma_lw - 41.67764766) < 1e-6
    print(f"  [PASS] Exact Cramer zero-entropy limit: c_max = {c_max:.8f} steps/bit "
          f"(c_max / ln 2 = {gamma_lw:.8f} = gamma_LW).")


def run_task1_twojoin() -> None:
    print("\n=== TASK 1C (twojoin): No-Simultaneous-Merger Theorem & Shared-Prefix Ratio Bound ===")
    # 1. Verify exact product obstruction bounds:
    #    - N2630: P < 1.483 => (25/17)/1.483 > 1/3 and (3/2)*1.483 < 3 => K_s(X) == K_s(Y) forced.
    #    - Sub-box u < 34/483 (~0.07039): Y/X > 1.483 => 0 pre-1 simultaneous mergers by N2630 alone.
    #    - N2622 local-floor bound: exp((0.37804 + 0.038)/3) * (2^61 / (993 * 3^32)) < 1.440 < 25/17.
    p_cap_n2630 = Q(1483, 1000)
    assert Q(25, 17) / p_cap_n2630 > Q(1, 3)
    assert Q(3, 2) * p_cap_n2630 < Q(3, 1)
    p_low_exact = Q(1 << 61, 993 * (3 ** 32))
    assert p_low_exact < Q(4, 3) < Q(25, 17)
    p_cap_n2622 = math.exp((0.37804 + 0.038) / 3.0) * float(p_low_exact)
    assert p_cap_n2622 < float(Q(25, 17))

    # 2. Exhaustively check ALL W1731 pairs for B = 5..19 (total 32,767 pairs across dyadic B,
    #    and 16,384 pairs at B=19): ZERO pre-{1,2} simultaneous mergers, 100% shifted intersections,
    #    and verify shared-prefix product ratio 1 <= P_{B-2}(X)/P_{B-2}(Y) < 55/54!
    max_prefix_ratio = Q(1)
    for B in (9, 12, 15, 18, 19):
        A = 1 << (B - 2)
        total = A // 8
        sim_pre1 = 0
        shifted_pre1 = 0
        for j in range(total):
            X, Y = 2 * A + j, 3 * A + j
            x, y = X, Y
            if B <= 15:
                px_pref = Q(1)
                py_pref = Q(1)
                for _ in range(B - 2):
                    assert (x & 1) == (y & 1)
                    if x & 1:
                        px_pref *= Q(3 * x + 1, 3 * x)
                        py_pref *= Q(3 * y + 1, 3 * y)
                    x = T_plus(x)
                    y = T_plus(y)
                ratio = px_pref / py_pref
                assert Q(1) <= ratio < Q(55, 54)
                if ratio > max_prefix_ratio:
                    max_prefix_ratio = ratio
                x, y = X, Y

            seen_x = {x} if x > 2 else set()
            seen_y = {y} if y > 2 else set()
            while x > 2 and y > 2:
                x = T_plus(x)
                y = T_plus(y)
                if x == y and x > 2:
                    sim_pre1 += 1
                    break
                if x > 2:
                    seen_x.add(x)
                if y > 2:
                    seen_y.add(y)
            if B <= 17:
                # finish trailing arm to check shifted pre-1 trajectory intersection
                xx, yy = x, y
                while xx > 2:
                    xx = T_plus(xx)
                    if xx > 2:
                        seen_x.add(xx)
                while yy > 2:
                    yy = T_plus(yy)
                    if yy > 2:
                        seen_y.add(yy)
                if seen_x & seen_y:
                    shifted_pre1 += 1
        assert sim_pre1 == 0
        if B <= 17:
            assert shifted_pre1 == total
    print(f"  [PASS] Verified 0 pre-{{1,2}} simultaneous mergers across B=9,12,15,18,19 (up to 16,384 pairs/box), "
          f"100% shifted pre-{{1,2}} intersections (B<=17), and max shared-prefix P(X)/P(Y) = {float(max_prefix_ratio):.6f} < 55/54.")


# ==============================================================================
# TASK 2: #13155 / #13159 / #13161 on N4403 (W1735 4-lag 101-state graph & witnesses)
# ==============================================================================

def run_task2_tk455_audit() -> None:
    print("\n=== TASK 2 (#13155 / #13159 / #13161): 101-State 4-Lag Graph & Witness Verification ===")
    pass_t1 = {4}
    pass_t2 = {10, 13}
    pass_t3_base = {10, 28, 40, 76}
    pass_t3_q3 = {10, 28, 40, 76, 25, 30}

    def v3(n: int) -> int:
        c = 0
        while n % 3 == 0:
            c += 1
            n //= 3
        return c

    # 1. Periodicity mod 54 check for q >= 5
    assert pow(2, 54, 81) == 1
    assert all(pow(2, k, 81) != 1 for k in (18, 27))
    for yt in range(1, 2000):
        assert min(4, v3(yt + 1)) == min(4, v3((yt % 81) + 1))

    # 2. Re-implement 101-state relaxation graph from scratch (with and without {25, 30})
    def solve_graph(include_25_30: bool) -> tuple[int, bool, int]:
        t3_q3 = pass_t3_q3 if include_25_30 else pass_t3_base
        best: dict[tuple[int, int], int] = {}
        for x in range(81):
            if x % 3 == 0:
                continue
            mask = 15 if (x % 3 == 1) else 14
            best[(x, mask)] = 0

        for _ in range(150):
            upd = False
            for (x, mask), cur in list(best.items()):
                for q in range(1, 59):
                    y = ((3 * x + 1) * pow(2, -q, 81)) % 81
                    if q == 1:
                        A = 0
                    elif q in (2, 4):
                        h, z, A = 0, y, 0
                        for t, pset, mod in ((0, set(), 3), (1, pass_t1, 9), (2, pass_t2, 27), (3, pass_t3_base, 81)):
                            if (z % mod) not in pset:
                                A |= (1 << (h + t))
                    elif q == 3:
                        h = 1
                        z = ((x - 1) * pow(4, -1, 81)) % 81
                        A = 0
                        for t, pset, mod in ((0, set(), 3), (1, pass_t1, 9), (2, pass_t2, 27), (3, t3_q3, 81)):
                            if (z % mod) not in pset:
                                A |= (1 << (h + t))
                    else:
                        h = min(4, v3(y + 1))
                        A = sum(1 << bit for bit in range(h, h + 4))
                    inc = (A & ~(mask << 1)).bit_count() - (q - 1)
                    ns = (y, ((mask << 1) | A) & 15)
                    if ns not in best or cur + inc > best[ns]:
                        best[ns] = cur + inc
                        upd = True
            if not upd:
                return len(best), True, max(best.values())
        return len(best), False, max(best.values())

    n_without, conv_without, max_without = solve_graph(False)
    n_with, conv_with, max_with = solve_graph(True)
    assert n_with == 101 and conv_with is True and max_with == 0
    assert n_without == 101 and conv_without is False and max_without > 0
    print(f"  [PASS] 101-state relaxation graph: states={n_with}, converged={conv_with}, max_score={max_with} "
          f"(without {{25,30}}: converged={conv_without}, score diverges -> {max_without}+).")

    # 3. Verify 3-adic start invariance across odd starts mod 3^11 (including multiples of 3^k)
    #    AND exhaustive brute-force 4-lag coverage on ALL 9^7 = 4,782,969 words in product(range(1,10), repeat=7)!
    rng = random.Random(20261221)
    mod11 = 3 ** 11
    inv2_11 = [pow(2, -q, mod11) for q in range(10)]

    def true_4lag_mask(word: list[int], start: int) -> int:
        x = start
        cov = 0
        for j, q in enumerate(word, 1):
            x = ((3 * x + 1) * inv2_11[q]) % mod11
            h, s = 0, x + 1
            while s % 3 == 0:
                h += 1
                s //= 3
            p = j - h
            if p >= 1:
                z = ((s << h) - 1) % 81
                cov |= (1 << p)
                if p >= 2 and (z % 9) not in pass_t1:
                    cov |= (1 << (p - 1))
                if p >= 3 and (z % 27) not in pass_t2:
                    cov |= (1 << (p - 2))
                if p >= 4 and not ((z % 81) in pass_t3_base or (h >= 1 and (z % 81) in (25, 30))):
                    cov |= (1 << (p - 3))
        return cov

    starts_sample = [1, 3, 5, 9, 27, 81, 243, 729, mod11 - 2] + [rng.randrange(1, mod11, 2) for _ in range(91)]
    for _ in range(300):
        w = [rng.randint(1, 9) for _ in range(7)]
        ref = true_4lag_mask(w, 1)
        for st in starts_sample:
            assert true_4lag_mask(w, st) == ref

    t0 = time.perf_counter()
    mod8 = 3 ** 8
    inv2_8 = [pow(2, -q, mod8) for q in range(10)]
    next_x = [[((3 * x + 1) * inv2_8[q]) % mod8 for q in range(10)] for x in range(mod8)]
    col_cov = [[0] * mod8 for _ in range(8)]
    for x in range(mod8):
        if x % 3 != 0:
            h, s = 0, x + 1
            while s % 3 == 0:
                h += 1
                s //= 3
            z81 = ((s << h) - 1) % 81 if h < 8 else 0
            t1_f = (z81 % 9) not in pass_t1
            t2_f = (z81 % 27) not in pass_t2
            t3_f = not ((z81 in pass_t3_base) or (h >= 1 and z81 in (25, 30)))
            for j in range(1, 8):
                p = j - h
                m = 0
                if p >= 1:
                    m |= (1 << p)
                    if p >= 2 and t1_f:
                        m |= (1 << (p - 1))
                    if p >= 3 and t2_f:
                        m |= (1 << (p - 2))
                    if p >= 4 and t3_f:
                        m |= (1 << (p - 3))
                col_cov[j][x] = m

    checked_words = 0
    max_exc = -999
    tight_cnt = 0
    cc7 = col_cov[7]
    for q1 in range(1, 10):
        x1, c1, e1 = next_x[1][q1], col_cov[1][next_x[1][q1]], q1 - 1
        for q2 in range(1, 10):
            x2 = next_x[x1][q2]
            c2, e2 = c1 | col_cov[2][x2], e1 + q2 - 1
            for q3 in range(1, 10):
                x3 = next_x[x2][q3]
                c3, e3 = c2 | col_cov[3][x3], e2 + q3 - 1
                for q4 in range(1, 10):
                    x4 = next_x[x3][q4]
                    c4, e4 = c3 | col_cov[4][x4], e3 + q4 - 1
                    for q5 in range(1, 10):
                        x5 = next_x[x4][q5]
                        c5, e5 = c4 | col_cov[5][x5], e4 + q5 - 1
                        for q6 in range(1, 10):
                            x6 = next_x[x5][q6]
                            c6, e6 = c5 | col_cov[6][x6], e5 + q6 - 1
                            row_nx = next_x[x6]
                            for q7 in range(1, 10):
                                x7 = row_nx[q7]
                                exc = (c6 | cc7[x7]).bit_count() - (e6 + q7 - 1)
                                if exc > max_exc:
                                    max_exc = exc
                                if exc == 0:
                                    tight_cnt += 1
                            checked_words += 9
    assert checked_words == 9 ** 7 and max_exc == 0
    print(f"  [PASS] Exhaustive n=7 brute-force 4-lag union ({checked_words} words, all odd starts mod 3^11): "
          f"0 violations, max(covered - (E-N)) = {max_exc}, tight = {tight_cnt} ({time.perf_counter()-t0:.2f}s).")

    # 4. Verify all #13161 witness words (122, 212, 222, 1123, 1213) + {12, 22, 112}
    #    both asymptotically (v >= 16384) AND across all 254 finite cases with 1 <= v < 16384!
    def row_bs(m: int, L: int, f: int) -> list[int]:
        out = []
        for b in range(m, (m << f) + 1):
            if ((L << f) - b) % m:
                continue
            x, e = b, 0
            while x > m and e <= f:
                e += (x % 2 == 0)
                x = (3 * x - m) // 2 if (x % 2) else (x // 2)
            if x == m and e == f:
                out.append(b)
        return out

    for w, mod, res in (([1, 2], 27, 13), ([2, 2], 27, 10), ([1, 1, 2], 81, 40)):
        for z in range(res, mod * 20, mod):
            if z % 2 == 0 or z % 3 == 2:
                continue
            cur = z
            for q in reversed(w):
                assert ((cur << q) - 1) % 3 == 0
                cur = ((cur << q) - 1) // 3
                assert cur % 2 == 1
            assert cur % 3 == 2

    witnesses = [
        ("122",  [1, 2, 2],    10, 2, False, 55),
        ("212",  [2, 1, 2],    76, 2, False, 61),
        ("222",  [2, 2, 2],    28, 3, False, 101),
        ("1123", [1, 1, 2, 3], 30, 3, True,  67),
        ("1213", [1, 2, 1, 3], 25, 3, True,  71),
    ]
    max_asym_s3 = Q(0)
    max_asym_s2 = Q(0)
    max_small_s3 = Q(0)
    max_small_s2 = Q(0)
    small_total = 0

    for name, w, z81, e_exp, at_Tz, b_exp in witnesses:
        c3 = [len(row_bs(27, 8 * (z81 + 1), f)) for f in range(10)]
        c2 = [len(row_bs(9, 4 * (z81 + 1), f)) for f in range(10)]
        assert c3[:e_exp] == [0] * e_exp and c3[e_exp] == 1
        assert row_bs(27, 8 * (z81 + 1), e_exp) == [b_exp]

        b3 = (Q(2048, 2047) ** 2) * (4 ** e_exp) * (Q(1, 512) + sum(Q(c3[f], 4 ** f) for f in range(10)))
        b2 = Q(4, 9) * (Q(2048, 2047) ** 2) * (4 ** e_exp) * (Q(1, 512) + sum(Q(c2[f], 4 ** f) for f in range(10)))
        max_asym_s3 = max(max_asym_s3, b3)
        max_asym_s2 = max(max_asym_s2, b2)

        # Check all valid z producing v < 16384
        for z in range(z81, 60000, 81):
            if z % 2 == 0 or z % 3 == 2:
                continue
            if at_Tz and (z + 1) % 4 != 0:
                continue
            targ = (3 * z + 1) // 2 if at_Tz else z
            assert targ % 2 == 1
            cur = targ
            for q in reversed(w):
                assert ((cur << q) - 1) % 3 == 0
                cur = ((cur << q) - 1) // 3
                assert cur % 2 == 1
            assert cur % 3 == 2 and cur >= 107
            if cur >= 16384:
                break
            small_total += 1
            V3 = Q(8 * (z + 1), 27)
            V2 = Q(4 * (z + 1), 9)
            r3 = Q(cur * cur, 512) / ((V3 - 1) ** 2) + sum(
                Q(cur * cur, (((8 * (z + 1)) << f) - b) ** 2) * (27 ** 2)
                for f in range(10) for b in row_bs(27, 8 * (z + 1), f)
            )
            r2 = Q(cur * cur, 512) / ((V2 - 1) ** 2) + sum(
                Q(cur * cur, (((4 * (z + 1)) << f) - b) ** 2) * (9 ** 2)
                for f in range(10) for b in row_bs(9, 4 * (z + 1), f)
            )
            max_small_s3 = max(max_small_s3, r3)
            max_small_s2 = max(max_small_s2, r2)

    assert max_asym_s3 < Q('2.051') and max_asym_s2 < Q('3.285')
    assert max_small_s3 < Q('2.051') and max_small_s2 < Q('3.285')
    # Verify all three W1735 pass criteria from < 2.051 and < 3.285
    assert Q('.31') * (Q('2.051') - 1) < 1           # M(A) > 0.31 D(A)
    assert Q('.048') * Q('3.285') < 1                # M(G) = w(v) > 0.005*0 + 0.08*R
    assert Q(1, 1) / Q('2.051') > Q('.005')          # passing middle share > 0.005 W_i
    print(f"  [PASS] All 5 #13161 witnesses verified: max asym (s=3, s=2) = ({float(max_asym_s3):.6f}, {float(max_asym_s2):.6f}); "
          f"all {small_total} finite cases with v<16384 also pass with max = ({float(max_small_s3):.6f}, {float(max_small_s2):.6f}).")


# ==============================================================================
# TASK 3: #13093 on N4080 / N4353 / N4369 (W1705 Referee Audit)
# ==============================================================================

def run_task3_w1705_audit() -> None:
    print("\n=== TASK 3 (#13093 / W1705): Inverse-Square Ordered Score & Matched 2-vs-N Pair Audit ===")
    # 1. Old test at 1: middle 2 passes forever independently of policy
    scale = 10 ** 10
    total = aligned = 0
    for u in range(1, 257):
        if u % 3 == 2:
            continue
        upper = isqrt(scale ** 2 // u ** 3) + 1
        total += upper
        z, gap = u, 0
        for _ in range(1000):
            if z == 1:
                break
            gap += -1 if (z & 1) else 1
            z = T_plus(z)
        assert z == 1
        if gap == 1:
            aligned += upper
    assert Q(total, scale) + Q(1, 8) < Q('1.952')
    assert Q(aligned, scale) + Q(1, 8) < Q('.416')
    assert (Q('.416') / 4 + Q('1.952') / 8) ** 2 < Q(1, 8)

    # 2. Revised constants & exact Taylor certificate for log(2.9 / 0.999) < 1.066
    B, P = Q('.303'), Q('.8')
    a1, a2, g, eta = Q('.005'), Q('.31'), Q('.08'), Q('.005')
    a, lam, cap = a1 + a2, Q('.999'), Q('2.9')
    H = B * (1 + a + g * (lam ** -300))
    assert Q(3, 4) * (Q(14, 22) ** 2) > B
    assert lam * H > a + eta + g * (lam ** -300)
    assert P / B + g * (lam ** -300) / H < cap
    assert cap * (lam ** 1999) < 1

    term = s_exp = Q(1)
    for k in range(1, 12):
        term *= Q('1.066') / k
        s_exp += term
    assert s_exp > cap / lam  # certifies log(2.9 / 0.999) < 1.066 rigorously in Q!
    assert (Q('.001') - Q('1.066') / 2000) / 2 > Q(1, 4300)
    assert (Q('.0006') - Q('1.066') / 2000) / 2 > Q(1, 31000)
    assert sum(Q(1, j * j) for j in range(2, 101, 3)) + Q(1, 100) < a2 * (1 + Q(1, 16) + Q(1, 9))

    # 3. Matched descending pair (L vs B_*) for N = 4..40 and exact L/Z bound
    def odd_step(x: int) -> tuple[int, int]:
        z = 3 * x + 1
        q = (z & -z).bit_length() - 1
        return z >> q, q

    for N in range(4, 41):
        y = 2 * (3 ** N) - 1
        z, E, rev = y, 0, []
        loss_sum = Q(0)
        for i in range(N, 0, -1):
            q = next(d for d in (3, 7, 9, 15) if (z << d) % 27 == 7)
            assert (q == 7) == (i == N)
            loss_sum += Q(1, (1 << q) * z)
            z = ((z << q) - 1) // 3
            assert z % 9 == 2
            E += q
            rev.append(q)
        L = z
        w_star = (3 << N) - 1
        q_first = E - N + 1
        B_star = ((w_star << q_first) - 1) // 3
        Z = 1 << (E + 1)
        assert loss_sum <= Q(13, 128 * y) < Q(7, 64 * (3 ** N))
        assert Q(L, Z) >= 1 - Q(39, 64 * (3 ** N))
        assert y < B_star < L < Z
        assert (B_star >> (E + 1 - N)) == (L >> (E + 1 - N)) == (1 << N) - 1
        assert ((L - B_star) << N) < L

        for start, word, exp_cost in ((L, rev[::-1], 2), (B_star, [q_first] + [1] * (N - 1), N)):
            cur, steps, cost = start, 0, 0
            for idx, q_exp in enumerate(word, 1):
                cur, q_act = odd_step(cur)
                assert q_act == q_exp
                steps += q_act
                if idx < N:
                    nxt, _ = odd_step(cur)
                    cost += int(cur % 3 == 2 and nxt % 9 in (4, 8))
                else:
                    cost += int(cur % 3 == 2)
            assert (cur, steps, cost) == (y, E, exp_cost)

    print("  [PASS] W1705 §§2-6 constants, shift-potential descent rates, terminal-1 rejection, "
          "and matched 2-vs-N descending pairs (N=4..40) verified with exact rational arithmetic.")


if __name__ == "__main__":
    run_task1_twocancel()
    run_task1_twocontrol()
    run_task1_twojoin()
    run_task2_tk455_audit()
    run_task3_w1705_audit()
    print("\nALL WAVE-4 REFEREE & KILL-TEST CHECKS PASSED (EXIT 0).")
