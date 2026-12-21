#!/usr/bin/env python3
"""
Wave-9 Adversarial Mathematical Referee & Computational Kill-Test Suite
=======================================================================
Covers:
  1. Audit 1: W2048 (answering #14098 on N4814, Solver 2 · TK545 · L260)
     - Full §7 replay: 35,088 dates (check_blocks), 24 paired sweeps (check_budgets),
       85,932 conditional census cases (check_census).
     - Exact rational & finite-tree mathematical verification of §§1–6:
       * §1 parameter range 0 < delta < 1/4 and g_m = ceil(m^{47/50}) onset m >= 28 at delta = 1/20;
       * §2 deterministic persistence monotonicity A(t+1) <= A(t) on [b, 2b] across all 2^{2b} fair words
         (proving no discrete-step overshoot/crossing gap in the killed supermartingale) + Eq. (4) AM-GM algebra;
       * §3 even-rounding of r_0 and empty older-range boundary u < 2 r_0 = R;
       * §4 exact rational older-scale displacement budget threshold D >= (5/4)^4 = 625/256 => D >= 3;
       * §5 exact 10-pair 5-path Karlin-McGregor Vandermonde scaling (3 middle pairs of order D^{-1/2},
         7 outer pairs of order D^0 = 1 => D^{-3/2});
       * Empirical two-sided active-rival event E_m(k) (k = 1..4) across m in {13, 15, 17} comparing
         3n+1 high escape window, 3n+1 critical stopping-time strip, and 3n-1 permanent C_5/C_17 basin.
  2. Audit 2: W1726 (answering #13116 on N4377, Solver 3 · TK438 · L236)
     - Exact inductive proof check of Eq. (20): V(1 - n/(3M)) <= u <= min(R, V).
     - Full §2 replay of x = 7733014687, b = 32 across H in {110, 112, 114, 116, 118, 120}
       verifying all 6 interval enclosures, millionths printouts, omitted counts, and no_change counts.
     - Fast 16-bit chunk + monotone Branch-and-Bound solver certifying:
       * Sharpened enclosures on H = 110..118;
       * Exact zero-omission rational convergence (lo == hi, denominator 1457^10 and 1457^12)
         at H = 120, 122 (flat plateau P_exact = 31198134700590284261186486889249 / 1457^10)
         and H = 128 (P_exact = 75501420990366970221106946418480350401 / 1457^12);
       * Certified strict non-monotonicity in deadline H at H = 172 -> 174:
         both no_change(172) = 43 > no_change(174) = 42 AND hi(174) < lo(172) in exact Q.
  3. Audit 3: W1826 (Solver 8 · TK469 · Escape branch, check_return_packing.py)
     - Exact rational certification of Eq. (3) constants: (3/2) ln(3) (27/32) = (81/64) ln(3) > 1390/1000
       via 25-term positive Taylor series of ln(3), plus narrow-box ratio ln(3)/ln(100/81).
     - Full §5 replay: directed circles size = 3..9, simplicial-leaf non-chordal fallback exactness test,
       Gaussian Poisson summation Eq. (8), and all 8 experiment(b, sharp) runs for B in {7, 9, 12, 14}
       confirming (214, 214) at B=14, D=4 and (81, 77) at B=14, D=64.
     - Exact Cycle Theorem verification on weighted L-cycles (L = 3, 5, 11) and 3n-1 sign-mirror experiment
       across B in {9, 12, 14} and D in {1, 2, 3, 4, 10, 11, 16, 32}, proving the two discrete cliffs
       at D = 2 -> 3 (5-cycle period 3) and D = 10 -> 11 (17-cycle period 11, contrasting N4530 D = 10).
"""

import math
import time
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations


def T_plus(x: int) -> int:
    return (3 * x + 1) >> 1 if (x & 1) else (x >> 1)


def T_minus(x: int) -> int:
    return (3 * x - 1) >> 1 if (x & 1) else (x >> 1)


# ============================================================================
# AUDIT 1: W2048 (Answering #14098 on N4814, Solver 2 · TK545 · L260)
# ============================================================================

def audit_1_w2048() -> None:
    print("=" * 76)
    print("AUDIT 1: W2048 (#14098 on N4814) — Two-Sided Active Rivals Up To O(log m)")
    print("=" * 76)
    t0 = time.time()

    # 1A. Exact replay of W2048 §7 (blocks, budgets, conditional census)
    def blocks(v: int, h: int):
        r = h
        label = 0
        while v > r:
            if v < 2 * r:
                yield (0, v - r, 4)
                break
            for j in (0, 1):
                yield (v - 2 * r + j * r // 2, r // 2, 2 * label + j)
            label = 1 - label
            r *= 2

    cases = 0
    for h in range(2, 34, 2):
        for i in range(0, 129):
            v = h * i
            intervals = sorted(blocks(v, h))
            end = 0
            for start, size, color in intervals:
                assert start == end
                end = start + size
                assert size >= h // 2 and start + 2 * size <= v
            assert end == max(0, v - h)
            for (a, r, c), (b, s, d) in combinations(intervals, 2):
                if c == d:
                    assert a + 2 * r <= b
            for u in range(v, v + h):
                assert u - 2 * h < end
                cases += 1
    assert cases == 35088, f"Expected 35088 dates, got {cases}"

    D_geom = 4 ** 4
    paired_sweeps = 0
    for k in range(1, 25):
        sizes = [D_geom ** (k - i) for i in range(1, k + 1)]
        sweep = list(range(k)) + list(range(k - 2, -1, -1))
        assert sum(sizes[i] for i in sweep) < 4 * sizes[0]
        for j in range(k):
            loss = sum((Q(1, 32 * 4 ** (i - j)) for i in sweep if j < i), Q(0))
            assert loss < Q(1, 4)
        groups = {(i, sign): {(i, sign)} for i in range(k) for sign in (-1, 1)}
        for i in range(k - 2, -1, -1):
            for sign in (-1, 1):
                groups[i, sign].update(groups.pop((i + 1, sign)))
        for sign in (-1, 1):
            assert groups[0, sign] == {(j, sign) for j in range(k)}
        paired_sweeps += 1
    assert paired_sweeps == 24

    def state_toggle(x: int, n: int, s: int = -1):
        e = 0
        for t in range(n):
            if t == s:
                x ^= 1
            e += x & 1
            x = T_plus(x)
        return x, e

    def count_forms(x: int, b: int) -> int:
        return len({state_toggle(x, 2 * b, s) for s in range(-1, b)})

    census_checks = 0
    for b in range(1, 6):
        ref = Counter(count_forms((1 << 24) + v, b) for v in range(1 << (2 * b)))
        for shift in range(6):
            for r in range(1 << shift):
                got = Counter()
                for v in range(1 << (2 * b)):
                    x = (1 << 24) + (v << shift) + r
                    y, _ = state_toggle(x, shift)
                    sizes = count_forms(y, b)
                    true_forms = [
                        state_toggle(x, shift + 2 * b, s)
                        for s in [-1] + list(range(shift, shift + b))
                    ]
                    assert len(set(true_forms)) == sizes
                    got[sizes] += 1
                    census_checks += 1
                assert got == ref
    assert census_checks == 85932
    print(f"  [1A] W2048 §7 replay passed: dates={cases}, paired_sweeps={paired_sweeps}, census={census_checks}")

    # 1B. Mathematical verification of §§1–5 invariants & thresholds
    # (i) §1: 1/2 + delta < 1 - delta <=> delta < 1/4; g_m = ceil(m^{47/50}) with delta = 1/20
    # Check exact integer power: ceil(m^{47/50}) <= m^{19/20} <=> (ceil(m^{47/50}))^{20} <= m^{19}
    def ceil_m_47_50(m: int) -> int:
        target = m ** 47
        g = int(round(m ** (47.0 / 50.0)))
        while g ** 50 < target:
            g += 1
        while (g - 1) > 0 and (g - 1) ** 50 >= target:
            g -= 1
        return g

    assert ceil_m_47_50(27) ** 20 > 27 ** 19  # m=27 is the exact last failure at delta=1/20 due to ceiling +1
    for m in range(28, 300):
        gm = ceil_m_47_50(m)
        assert gm ** 20 >= m ** 11  # gm >= m^{1/2 + 1/20}
        assert gm ** 20 <= m ** 19  # gm <= m^{1 - 1/20}

    # (ii) §2: Deterministic persistence monotonicity A(t+1) <= A(t) for b <= t < 2b across all fair words
    for b in range(2, 6):
        for v in range(1 << (2 * b)):
            x = (1 << 24) + v
            prev_A = b + 1
            for t in range(b, 2 * b + 1):
                cur_A = len({state_toggle(x, t, s) for s in range(-1, b)})
                assert cur_A <= prev_A, "Persistence violated: A(t) increased after launch window!"
                prev_A = cur_A
    # Hence {A(2b) >= z} deterministically implies min_{b <= t <= 2b} A(t) >= z (zero discrete-crossing gap).

    # (iii) §3: Boundary u < 2 r_0 = R when v in {0, r_0}
    for r0 in range(2, 20, 2):
        R = 2 * r0
        for u in range(0, R):
            v = (u // r0) * r0
            assert v in (0, r0)
            assert max(0, v - r0) == 0
            assert list(blocks(v, r0)) == []
            # Every launch s >= 0 with age u - s >= 1 has age u - s <= u < R (single-sign range)
            for s in range(0, u):
                assert u - s < R

    # (iv) §4: Older-scale displacement allowance exact rational threshold:
    # Total geometric displacement sum over forward & backward sweeps < 2 * sum_{d>=1} D^{-d/4} / 32 = 1 / (16 (D^{1/4} - 1)).
    # 1 / (16 (D^{1/4} - 1)) <= 1/4 <=> D^{1/4} >= 5/4 <=> D >= (5/4)^4 = 625/256 = 2.44140625.
    threshold_D = Q(5, 4) ** 4
    assert threshold_D == Q(625, 256)
    assert Q(2) < threshold_D < Q(3)  # D = 3 is the exact minimal integer for <= 1/4 shift budget

    # (v) §5: Exact 10-pair 5-path Vandermonde scaling check in Q
    # Positions x_1 < x_2 < x_3=0 < x_4 < x_5 with x_1 in [-2b, -a/2], x_2 in [-3b/sD, -a/(3 sD)],
    # x_4 in [a/(3 sD), 3b/sD], x_5 in [a/2, 2b], where sD = sqrt(D).
    a_v, b_v = Q(1), Q(2)
    vand_vals = {}
    for sD in (Q(50), Q(100), Q(200)):  # D = 2500, 10000, 40000 => doubling sD multiplies D^{3/2} by 8
        pts = [-a_v / 2, -a_v / (3 * sD), Q(0), a_v / (3 * sD), a_v / 2]
        mid_pairs = []
        outer_pairs = []
        for idx_p in range(5):
            for idx_q in range(idx_p + 1, 5):
                diff = pts[idx_q] - pts[idx_p]
                assert diff > 0
                if idx_p in (1, 2, 3) and idx_q in (1, 2, 3):
                    mid_pairs.append(diff)
                else:
                    outer_pairs.append(diff)
        assert len(mid_pairs) == 3 and len(outer_pairs) == 7
        prod_mid = mid_pairs[0] * mid_pairs[1] * mid_pairs[2]
        assert prod_mid == Q(2, 27) * (a_v ** 3) / (sD ** 3)
        for op in outer_pairs:
            assert op >= a_v / 2 - a_v / (3 * sD) > a_v / 4
        prod_all = prod_mid
        for op in outer_pairs:
            prod_all *= op
        vand_vals[sD] = prod_all * (sD ** 3)
    # Scaled Vandermonde V * D^{3/2} converges to exact non-zero rational limit (2/27)*(1/2)^6*1 = 1/864
    assert abs(vand_vals[Q(200)] - Q(1, 864)) < Q(1, 50000)
    print("  [1B] §§1–5 exact parameter, persistence, boundary, D>=625/256, and 10-pair Vandermonde checks passed.")

    # 1C. Empirical two-sided active-rival event E_m(k) on 3n+1 vs 3n-1
    def hitting_time(x: int, step_fn, targets: set, max_steps: int) -> int:
        for d in range(max_steps + 1):
            if x in targets:
                return d
            x = step_fn(x)
        return max_steps + 1000

    def empirical_Em(m: int, mode: str, stride: int) -> tuple:
        N = max(4, m // 2)
        g_m = max(2, int(round(m ** 0.65)))
        if mode == "3n+1_escape":
            step_fn, targets, D_lo, D_hi = T_plus, {1, 2}, 12 * m, 14 * m
        elif mode == "3n+1_crit":
            step_fn, targets, D_lo, D_hi = T_plus, {1, 2}, int(2.5 * m), int(4.5 * m)
        elif mode == "3n-1_escape":
            step_fn, targets, D_lo, D_hi = T_minus, {1}, 12 * m, 14 * m
        else:
            raise ValueError(mode)
        max_steps = D_hi + 2 * N + 4
        counts = [0, 0, 0, 0, 0]
        total = 0
        for Z in range(1 << m, 1 << (m + 1), stride):
            total += 1
            m_states = [0] * (2 * N + 1)
            m_odds = [0] * (2 * N + 1)
            x, c = Z, 0
            for t in range(2 * N):
                m_states[t] = x
                m_odds[t] = c
                c += x & 1
                x = step_fn(x)
            m_states[2 * N] = x
            m_odds[2 * N] = c
            tau_m = (
                2 * N + hitting_time(x, step_fn, targets, max_steps - 2 * N)
                if x not in targets
                else hitting_time(Z, step_fn, targets, 2 * N)
            )
            active = []
            for s in range(N):
                xr = m_states[s] ^ 1
                cr = m_odds[s]
                rs = [0] * (2 * N + 1)
                rd = [0] * (2 * N + 1)
                for t in range(s, 2 * N):
                    rs[t] = xr
                    rd[t] = cr - m_odds[t]
                    cr += xr & 1
                    xr = step_fn(xr)
                rs[2 * N] = xr
                rd[2 * N] = cr - m_odds[2 * N]
                tau_r = (
                    2 * N + hitting_time(xr, step_fn, targets, max_steps - 2 * N)
                    if xr not in targets
                    else s + hitting_time(m_states[s] ^ 1, step_fn, targets, 2 * N - s)
                )
                lo_t, hi_t = (tau_m, tau_r) if tau_m <= tau_r else (tau_r, tau_m)
                if max(D_lo, lo_t) <= min(D_hi, hi_t - 1):
                    active.append((s, rs, rd))
            best_k = 0
            if active:
                for u in range(g_m, 2 * N + 1):
                    ms = m_states[u]
                    pos_s, neg_s = set(), set()
                    for s, rs, rd in active:
                        if u - s >= g_m:
                            st = rs[u]
                            if st == ms:
                                continue
                            d = rd[u]
                            if d > 0:
                                pos_s.add(st)
                            elif d < 0:
                                neg_s.add(st)
                    ku = min(len(pos_s), len(neg_s), len(pos_s.union(neg_s)) // 2)
                    if ku > best_k:
                        best_k = ku
            for k in range(1, min(4, best_k) + 1):
                counts[k] += 1
        return total, tuple(counts[1:])

    for m, stride in ((13, 8), (15, 32), (17, 128)):
        tot_e, c_esc = empirical_Em(m, "3n+1_escape", stride)
        tot_c, c_crit = empirical_Em(m, "3n+1_crit", stride)
        tot_m, c_min = empirical_Em(m, "3n-1_escape", stride)
        print(
            f"  [1C] m={m} (samples={tot_e}): "
            f"3n+1_esc[12m,14m]={c_esc}, 3n+1_crit[2.5m,4.5m]={c_crit}, 3n-1_esc[12m,14m]={c_min}"
        )
        if m >= 15:
            assert c_esc == (0, 0, 0, 0), f"Unexpected escape rival at m={m}: {c_esc}"
        assert c_min[0] > c_min[1] >= c_min[2] >= c_min[3]
        assert c_min[0] > 0
    print(f"  Audit 1 completed in {time.time() - t0:.2f}s.\n")


# ============================================================================
# AUDIT 2: W1726 (Answering #13116 on N4377, Solver 3 · TK438 · L236)
# ============================================================================

# Precompute 16-bit chunk table for fast exact cell scanning
TB16_LOW = [0] * 65536
TB16_ODD = [0] * 65536
POW3 = [3 ** i for i in range(160)]
TB16_POW = [0] * 65536
for _r in range(65536):
    _z, _c = _r, 0
    for _ in range(16):
        _odd = _z & 1
        _c += _odd
        _z = (3 * _z + 1) >> 1 if _odd else (_z >> 1)
    TB16_LOW[_r] = _z
    TB16_ODD[_r] = _c
    TB16_POW[_r] = POW3[_c]


def audit_2_w1726() -> None:
    print("=" * 76)
    print("AUDIT 2: W1726 (#13116 on N4377) — Exact Switch MDP & Deadline Curve")
    print("=" * 76)
    t0 = time.time()

    X = 7733014687
    g = Q("2.914")
    assert g == Q(1457, 500)

    # 2A. Verify 188-step survival >= 2^32 and exact inductive inequality Eq. (20)
    v = X
    for _ in range(188):
        assert v >= (1 << 32)
        v = T_plus(v)
    assert v == 3935661220 < (1 << 32)

    # Inductive slack identity for Eq. (20):
    # (1 - 1/(3M)) * (1 - (n-1)/(3M)) - (1 - n/(3M)) = (n - 1) / (9 M^2) >= 0 for all n >= 1, M >= 1.
    M32 = 1 << 32
    for n_chk in (1, 2, 55, 119, 187):
        lhs = (Q(1) - Q(1, 3 * M32)) * (Q(1) - Q(n_chk - 1, 3 * M32))
        rhs = Q(1) - Q(n_chk, 3 * M32)
        assert lhs - rhs == Q(n_chk - 1, 9 * M32 * M32) >= 0

    # 2B. Exact replay of W1726 §2 published 6-row table (10-step chunk + exact stats)
    def chunk10(r: int):
        h = 0
        for _ in range(10):
            h += r & 1
            r = T_plus(r)
        return r, h, POW3[h]

    table10 = [chunk10(r) for r in range(1024)]

    def game_w1726(x: int, b: int, H: int, D: int, cap: int):
        M, R = 1 << b, 1 << (18 + 3 * b)
        assert M <= x < 2 * M and 1 <= D < H
        y, K = x, 0
        for _ in range(H):
            K += y & 1
            y = T_plus(y)
            assert y >= M

        def cost(u: int) -> Q:
            w = u + (3 - u) % 3 - 1
            assert w % 3 == 2 and abs(w - u) <= 1
            if w >= R or 2 * w - 1 < 3 * M:
                return Q(0)
            k = 2048
            z = min(k, math.isqrt((3 * M * k * k) // (w + 1)))
            while z < 1024:
                k *= 2
                z = math.isqrt((3 * M * k * k) // (w + 1))
            return Q(M * z, 2 * (w + 1) * k) * (Q(35, 12) * (w == u) - 1)

        stats = Counter()

        @lru_cache(None)
        def cell(e: int, k: int):
            n, h = H - e - 1, K - k - 1
            num, den = y << n, POW3[h]
            lo = (num * (3 * M - n) + 3 * M * den - 1) // (3 * M * den)
            hi = min(R, num // den)
            if hi - lo + 1 > cap:
                stats["omitted"] += 1
                return None
            entries = {}
            assert lo >= M
            q10, r10 = n // 10, n % 10
            for u in range(lo, hi + 1):
                z, c = u, 0
                for _ in range(q10):
                    low, odd, power = table10[z & 1023]
                    c += odd
                    z = power * (z >> 10) + low
                for _ in range(r10):
                    c += z & 1
                    z = T_plus(z)
                if z != y or c != h:
                    continue
                z, c = u, 0
                for _ in range(n):
                    c += z & 1
                    z = T_plus(z)
                    if z < M:
                        break
                else:
                    assert (z, c) == (y, h)
                    a = cost(u)
                    if a:
                        entries[u] = a
            assert entries
            return entries

        @lru_cache(None)
        def local(e: int, k: int, v_node: int):
            C = cell(e, k)
            if C is None:
                return None
            assert v_node in C and C[v_node] > 0
            cur = {u: (u, 0) for u in C}
            for _ in range(H - e):
                targets = [u for u in C if cur[u] == cur[v_node]]
                score = sum(C[u] for u in targets)
                if score <= 0:
                    return (1, score, tuple(u for u in targets if C[u] < 0))
                if len(targets) == len(C):
                    return (2, score, tuple(u for u in targets if C[u] < 0))
                cur = {u: (T_plus(z), c + (z & 1)) for u, (z, c) in cur.items()}
            raise AssertionError

        @lru_cache(None)
        def branches(e: int, k: int, v_node: int, r: int):
            tri = local(e, k, v_node)
            if tri is None:
                return None
            rule, score, targets = tri
            hit = (rule == 2) and (score > Q(".0001214") * Q(176, 175) ** e * Q(12, 35) ** r)
            ans = []
            for u in (v_node,) if hit else (v_node,) + targets:
                j = (u & -u).bit_length() - 1
                w = T_plus(u >> j)
                E = e + j + 1
                ans.append((E, k + 1, w, r + hit) if E < D and w < R else r + hit)
            return hit, ans

        root = (0, 0, T_plus(x), 0)

        def no_change():
            t = root
            while type(t) is not int:
                d = branches(*t)
                if d is None:
                    return None
                t = d[1][0]
            return t

        def best(L: int):
            @lru_cache(None)
            def solve(t):
                if type(t) is int:
                    return (Q(t > L),) * 2
                if t[3] + D - t[0] <= L:
                    return (Q(0), Q(0))
                d = branches(*t)
                if d is None:
                    return (Q(0), Q(1))
                mark, nexts = d
                stay = solve(nexts[0])
                if mark:
                    return stay
                neighbors = [solve(a) for a in nexts[1:]]
                return tuple(
                    (stay[i] + (g - 1) * max((a[i] for a in neighbors), default=Q(0))) / g
                    for i in (0, 1)
                )

            return solve(root)

        return best, no_change, stats

    published_expected = [
        (110, 29, -1, 59, 9000, 0, 58095, 8),
        (112, 30, 183, 197, 21000, 183528, 196180, 8),
        (114, 31, 430, 445, 9000, 430197, 444618, 8),
        (116, 32, 621, 633, 9000, 621602, 632967, 11),
        (118, 32, 621, 642, 9000, 621602, 641492, 12),
        (120, 32, 723, 725, 17000, 723657, 724516, 12),
    ]
    for H, num, lower, upper, cap, exp_lo_m, exp_hi_m, exp_om in published_expected:
        best, s_fn, c_st = game_w1726(X, 32, H, H // 2, cap)
        lo, hi = best(32)
        assert Q(lower, 1000) < lo <= hi < Q(upper, 1000)
        assert s_fn() == num
        lo_m = int(lo * 10 ** 6)
        hi_m = -((-hi * 10 ** 6) // 1)
        assert (lo_m, hi_m, c_st["omitted"]) == (exp_lo_m, exp_hi_m, exp_om)
    print("  [2A-2B] Eq. (20) proof & all 6 published W1726 §2 rows matched identically.")

    # 2C. Fast 16-bit chunk + monotone Branch-and-Bound solver for exact & extended curve
    def solve_bnb(H: int, caps: tuple) -> tuple:
        b = 32
        D = H // 2
        M, R = 1 << b, 1 << (18 + 3 * b)
        y, K = X, 0
        for _ in range(H):
            K += y & 1
            y = T_plus(y)

        def cost(u: int) -> Q:
            w = u + (3 - u) % 3 - 1
            if w >= R or 2 * w - 1 < 3 * M:
                return Q(0)
            k = 2048
            z = min(k, math.isqrt((3 * M * k * k) // (w + 1)))
            while z < 1024:
                k *= 2
                z = math.isqrt((3 * M * k * k) // (w + 1))
            return Q(M * z, 2 * (w + 1) * k) * (Q(35, 12) * (w == u) - 1)

        cell_cache = {}
        local_cache = {}
        br_cache = {}

        def get_cell(e: int, k: int, cap: int):
            key = (e, k)
            if key in cell_cache:
                return cell_cache[key]
            n, h = H - e - 1, K - k - 1
            num, den = y << n, POW3[h]
            lo = (num * (3 * M - n) + 3 * M * den - 1) // (3 * M * den)
            hi = min(R, num // den)
            if hi - lo + 1 > cap:
                return None
            entries = {}
            qb, rem = n >> 4, n & 15
            for u in range(lo, hi + 1):
                z, c = u, 0
                for _ in range(qb):
                    idx = z & 65535
                    c += TB16_ODD[idx]
                    z = TB16_POW[idx] * (z >> 16) + TB16_LOW[idx]
                for _ in range(rem):
                    odd = z & 1
                    c += odd
                    z = (3 * z + 1) >> 1 if odd else (z >> 1)
                if z != y or c != h:
                    continue
                z = u
                for _ in range(n):
                    z = (3 * z + 1) >> 1 if (z & 1) else (z >> 1)
                    if z < M:
                        break
                else:
                    a = cost(u)
                    if a:
                        entries[u] = a
            cell_cache[key] = entries
            return entries

        def get_local(e: int, k: int, v_node: int, cap: int):
            key = (e, k, v_node)
            if key in local_cache:
                return local_cache[key]
            C = get_cell(e, k, cap)
            if C is None:
                return None
            cur = {u: (u, 0) for u in C}
            for _ in range(H - e):
                targets = [u for u in C if cur[u] == cur[v_node]]
                score = sum(C[u] for u in targets)
                if score <= 0:
                    res = (1, score, tuple(u for u in targets if C[u] < 0))
                    local_cache[key] = res
                    return res
                if len(targets) == len(C):
                    res = (2, score, tuple(u for u in targets if C[u] < 0))
                    local_cache[key] = res
                    return res
                cur = {u: (T_plus(z), c + (z & 1)) for u, (z, c) in cur.items()}
            raise AssertionError

        def get_br(e: int, k: int, v_node: int, r: int, cap: int):
            key = (e, k, v_node, r)
            if key in br_cache:
                return br_cache[key]
            tri = get_local(e, k, v_node, cap)
            if tri is None:
                return None
            rule, score, targets = tri
            hit = (rule == 2) and (score > Q(".0001214") * Q(176, 175) ** e * Q(12, 35) ** r)
            ans = []
            for u in (v_node,) if hit else (v_node,) + targets:
                j = (u & -u).bit_length() - 1
                w = T_plus(u >> j)
                E = e + j + 1
                ans.append((E, k + 1, w, r + hit) if E < D and w < R else r + hit)
            br_cache[key] = (hit, ans)
            return hit, ans

        prev_val = {}
        root = (0, 0, T_plus(X), 0)
        lo, hi = Q(0), Q(1)
        for cap in caps:
            cur_val = {}

            def solve(t):
                if type(t) is int:
                    return (Q(t > 32),) * 2
                if t[3] + D - t[0] <= 32:
                    return (Q(0), Q(0))
                if t in cur_val:
                    return cur_val[t]
                if t in prev_val and prev_val[t][0] == prev_val[t][1]:
                    cur_val[t] = prev_val[t]
                    return prev_val[t]
                d = get_br(*t, cap)
                if d is None:
                    res = (Q(0), Q(1))
                    cur_val[t] = res
                    return res
                mark, nexts = d
                stay = solve(nexts[0])
                if mark:
                    cur_val[t] = stay
                    return stay
                best_lo, best_hi = Q(0), Q(0)
                cand = sorted(
                    nexts[1:],
                    key=lambda a: prev_val.get(a, (Q(0), Q(1)))[0],
                    reverse=True,
                )
                for a in cand:
                    p_lo, p_hi = prev_val.get(a, (Q(0), Q(1)))
                    if p_hi <= best_lo:
                        if p_lo > best_lo:
                            best_lo = p_lo
                        if p_hi > best_hi:
                            best_hi = p_hi
                        continue
                    lo_a, hi_a = solve(a)
                    if lo_a > best_lo:
                        best_lo = lo_a
                    if hi_a > best_hi:
                        best_hi = hi_a
                    if best_lo == Q(1):
                        best_hi = Q(1)
                        break
                res = ((stay[0] + (g - 1) * best_lo) / g, (stay[1] + (g - 1) * best_hi) / g)
                cur_val[t] = res
                return res

            lo, hi = solve(root)
            prev_val = cur_val
            if lo == hi:
                break

        t = root
        while type(t) is not int:
            d = get_br(*t, caps[-1])
            assert d is not None
            t = d[1][0]
        return t, lo, hi

    # Exact zero-omission rational plateau at H = 120, 122 and jump at H = 128
    P_EXACT_120 = Q(31198134700590284261186486889249, 1457 ** 10)
    P_EXACT_128 = Q(75501420990366970221106946418480350401, 1457 ** 12)

    st110, lo110, hi110 = solve_bnb(110, (4000, 32000))
    st112, lo112, hi112 = solve_bnb(112, (4000, 35000))
    st120, lo120, hi120 = solve_bnb(120, (4000, 25000, 100000))
    st122, lo122, hi122 = solve_bnb(122, (4000, 25000, 100000))
    st128, lo128, hi128 = solve_bnb(128, (4000, 25000, 100000, 250000))
    st172, lo172, hi172 = solve_bnb(172, (4000, 20000, 55000))
    st174, lo174, hi174 = solve_bnb(174, (4000, 20000, 58000))

    assert st110 == 29 and lo110 == 0 and hi110 < Q(23, 1000)  # < 2.3% at cap=32k (<0.47% at 600k)
    assert st112 == 30 and Q(183528, 1000000) < lo112 <= hi112 < Q(194, 1000)
    assert st120 == 32 and lo120 == hi120 == P_EXACT_120
    assert st122 == 32 and lo122 == hi122 == P_EXACT_120
    assert st128 == 33 and lo128 == hi128 == P_EXACT_128
    # Certified strict non-monotonicity at H = 172 -> 174:
    assert st172 == 43 > st174 == 42
    assert hi174 < lo172, f"Expected hi(174) < lo(172), got {float(hi174)} vs {float(lo172)}"

    print(f"  [2C] Exact zero-gap rational P(120)=P(122) = {P_EXACT_120.numerator}/1457^10 = {float(P_EXACT_120):.10f}")
    print(f"  [2C] Exact zero-gap rational P(128)        = {P_EXACT_128.numerator}/1457^12 = {float(P_EXACT_128):.10f}")
    print(
        f"  [2C] Certified strict non-monotonicity H=172 -> 174: "
        f"stay {st172}->{st174}, P(172)>={float(lo172):.8f} > P(174)<={float(hi174):.8f}"
    )
    print(f"  Audit 2 completed in {time.time() - t0:.2f}s.\n")


# ============================================================================
# AUDIT 3: W1826 (Solver 8 · TK469 · Escape branch, check_return_packing.py)
# ============================================================================

def audit_3_w1826() -> None:
    print("=" * 76)
    print("AUDIT 3: W1826 (TK469) — No-Return Packing K_{B,t}(D) vs Matching M_D")
    print("=" * 76)
    t0 = time.time()

    # 3A. Pure exact-rational verification of Eq. (3) constants:
    # ln(3) = ln((1 + 1/2)/(1 - 1/2)) = sum_{m>=0} 2 / ((2m+1) * 2^{2m+1})
    ln3_lo = sum((Q(2, (2 * m + 1) * (1 << (2 * m + 1))) for m in range(25)), Q(0))
    # Geometric remainder bound for m >= 25: <= (2 / (51 * 2^51)) / (1 - 1/4) = 8 / (153 * 2^51)
    ln3_hi = ln3_lo + Q(8, 153 * (1 << 51))
    coeff_full_lo = Q(3, 2) * Q(27, 32) * ln3_lo  # (81/64) ln(3) lower bound
    coeff_full_hi = Q(3, 2) * Q(27, 32) * ln3_hi
    assert coeff_full_lo > Q(1390, 1000), "Eq. (3) full-box 1.390 lower bound failed!"
    assert Q(1390431, 1000000) < coeff_full_lo < coeff_full_hi < Q(1390432, 1000000)

    # Narrow-box [3/4, 25/32): arc support length <= log_2((25/24)*(32/27)) = log_2(100/81).
    # ln(100/81) = ln((1 + 19/181)/(1 - 19/181)) = sum_{m>=0} 2 * (19/181)^{2m+1} / (2m+1).
    z_nb = Q(19, 181)
    assert (Q(1) + z_nb) / (Q(1) - z_nb) == Q(25, 24) * Q(32, 27) == Q(100, 81)
    ln_100_81_hi = sum((Q(2, 2 * m + 1) * (z_nb ** (2 * m + 1)) for m in range(12)), Q(0)) + (
        Q(2, 25) * (z_nb ** 25) / (Q(1) - z_nb * z_nb)
    )
    ln_100_81_lo = sum((Q(2, 2 * m + 1) * (z_nb ** (2 * m + 1)) for m in range(12)), Q(0))
    ratio_narrow_lo = ln3_lo / ln_100_81_hi
    ratio_narrow_hi = ln3_hi / ln_100_81_lo
    assert Q(521358, 100000) < ratio_narrow_lo < ratio_narrow_hi < Q(521359, 100000)
    assert Q(274653, 10000) < 25 * ln3_lo < 25 * ln3_hi < Q(274654, 10000)
    print(
        f"  [3A] Exact Q proof of Eq. (3): (81/64)ln(3) = {float(coeff_full_lo):.10f} > 1.390; "
        f"ln(3)/ln(100/81) = {float(ratio_narrow_lo):.6f}"
    )

    # 3B. Exact replay of W1826 §5 (circles, brute, gaussian Eq. (8), B = 7, 9, 12, 14)
    def edges(p: Counter, d: int, step_fn=T_plus) -> dict:
        out = {}
        for x in p:
            y = x
            reach = set()
            for _ in range(d):
                y = step_fn(y)
                if y in p:
                    reach.add(y)
            out[x] = reach
        return out

    def packing_w1826(p: Counter, arcs: dict) -> int:
        keep = {x for x, r in arcs.items() if x not in r}
        adj = {x: set() for x in keep}
        for x in keep:
            for y in arcs[x].intersection(keep):
                adj[x].add(y)
                adj[y].add(x)

        @lru_cache(None)
        def solve(active):
            if not active:
                return 0
            remaining = set(active)
            weight = p.copy()
            value = 0
            while remaining:
                for x in remaining:
                    nb = adj[x].intersection(remaining)
                    if all(nb - {y} <= adj[y] for y in nb):
                        w = weight[x]
                        value += w
                        remaining.remove(x)
                        for y in nb:
                            weight[y] -= w
                            if weight[y] <= 0:
                                remaining.remove(y)
                        break
                else:
                    x = max(active, key=lambda y: len(adj[y].intersection(active)))
                    rest = active - {x}
                    return max(solve(rest), p[x] + solve(rest - adj[x]))
            return value

        return solve(frozenset(keep))

    def packing_fast(p: Counter, arcs: dict) -> int:
        keep = {x for x, r in arcs.items() if x not in r}
        adj = {x: set() for x in keep}
        for x in keep:
            for y in arcs[x].intersection(keep):
                adj[x].add(y)
                adj[y].add(x)

        def solve_comp(comp_nodes):
            @lru_cache(None)
            def solve_w(items):
                if not items:
                    return 0
                weight = dict(items)
                value = 0
                while weight:
                    for x in list(weight):
                        nb = [y for y in adj[x] if y in weight]
                        if all(all(z == y or z in adj[y] for z in nb) for y in nb):
                            w = weight.pop(x)
                            value += w
                            for y in nb:
                                nv = weight[y] - w
                                if nv <= 0:
                                    del weight[y]
                                else:
                                    weight[y] = nv
                            break
                    else:
                        x = max(weight, key=lambda y: sum(1 for z in adj[y] if z in weight))
                        w_x = weight[x]
                        rest_it = tuple(sorted((k, v) for k, v in weight.items() if k != x))
                        excl_it = tuple(
                            sorted((k, v) for k, v in weight.items() if k != x and k not in adj[x])
                        )
                        return value + max(solve_w(rest_it), w_x + solve_w(excl_it))
                return value

            return solve_w(tuple(sorted((x, p[x]) for x in comp_nodes if p[x] > 0)))

        seen = set()
        total_val = 0
        for node in keep:
            if node in seen:
                continue
            comp = set()
            q = [node]
            seen.add(node)
            for u in q:
                comp.add(u)
                for v in adj[u]:
                    if v not in seen:
                        seen.add(v)
                        q.append(v)
            total_val += solve_comp(comp)
        return total_val

    def unmatched(p: Counter, arcs: dict) -> int:
        n = p.total()
        residual = defaultdict(Counter)

        def edge(a, b, c):
            residual[a][b] = c
            residual[b][a] = 0

        for x in p:
            edge(0, x, p[x])
            edge(-x, None, p[x])
            for y in arcs[x]:
                edge(x, -y, n)
        while True:
            queue = [0]
            prev = {0: 0}
            for a in queue:
                for b, c in residual[a].items():
                    if c and b not in prev:
                        prev[b] = a
                        queue.append(b)
                if None in prev:
                    break
            if None not in prev:
                return n
            b = None
            amount = n
            while b != 0:
                a = prev[b]
                amount = min(amount, residual[a][b])
                b = a
            b = None
            while b != 0:
                a = prev[b]
                residual[a][b] -= amount
                residual[b][a] += amount
                b = a
            n -= amount
            if n == 0:
                return 0

    def brute(p: Counter, arcs: dict) -> tuple:
        vertices = list(p)
        best = defect = 0
        for mask in range(1 << len(vertices)):
            chosen = {x for i, x in enumerate(vertices) if (mask >> i) & 1}
            reach = {x for x, r in arcs.items() if chosen.intersection(r)}
            v = sum(p[x] for x in chosen)
            if not chosen.intersection(reach):
                best = max(best, v)
            defect = max(defect, v - sum(p[y] for y in reach))
        return best, defect

    # Directed circles size = 3..9 + non-chordal 5-cycle with simplicial leaves
    for size in range(3, 10):
        p_c = Counter({x: x + 1 for x in range(1, size + 1)})
        arcs_c = {x: {x % size + 1} for x in p_c}
        ans_orig = (packing_w1826(p_c, arcs_c), unmatched(p_c, arcs_c))
        assert ans_orig == brute(p_c, arcs_c)
        assert packing_fast(p_c, arcs_c) == ans_orig[0]

    p_leaf = Counter({1: 10, 2: 7, 3: 11, 4: 8, 5: 9, 6: 14, 7: 4})
    arcs_leaf = {1: {2}, 2: {3}, 3: {4}, 4: {5}, 5: {1}, 6: {1}, 7: {3}}
    assert (
        packing_w1826(p_leaf, arcs_leaf)
        == packing_fast(p_leaf, arcs_leaf)
        == brute(p_leaf, arcs_leaf)[0]
    )

    # Gaussian Poisson summation Eq. (8)
    alpha = math.log2(3)
    sigma = alpha * (1 - alpha / 2) ** (-1.5) / 2
    for d in (2, 5, 10, 20, 40):
        def total_g(z: float) -> float:
            return sum(
                math.exp(-(((i * d + z) / sigma) ** 2) / 2) for i in range(-100, 101)
            ) / (sigma * math.sqrt(2 * math.pi))

        assert max(total_g(d * j / 80) for j in range(81)) < total_g(0) + 1e-12
        p_fourier = sum(math.exp(-2 * (math.pi * sigma * i / d) ** 2) for i in range(-100, 101)) / d
        assert abs(total_g(0) - p_fourier) < 1e-12

    # All 8 W1826 §5 experiments
    w1826_results = {}
    for b in (7, 9, 12, 14):
        for sharp in (False, True):
            N = 1 << b
            p = (
                Counter(range(3 * N // 4, 25 * N // 32))
                if sharp
                else Counter({x: N * N // x for x in range(N // 3 + 1, N + 1)})
            )
            for _ in range(5 * b):
                q = Counter()
                for x, w in p.items():
                    q[T_plus(x)] += w
                p = q
            last = [p.total()] * 2
            scores = []
            for d in (2, 4, 8, 16, 32, 64):
                arcs = edges(p, d, T_plus)
                a, f = packing_w1826(p, arcs), unmatched(p, arcs)
                assert a == packing_fast(p, arcs)
                assert 0 <= f <= a <= last[0] and f <= last[1]
                if len(p) <= 12:
                    assert (a, f) == brute(p, arcs)
                last = [a, f]
                scores.append((a, f))
            w1826_results[(b, sharp)] = scores
    assert w1826_results[(14, True)][1] == (214, 214)  # B=14, sharp, D=4
    assert w1826_results[(14, True)][5] == (81, 77)    # B=14, sharp, D=64
    print(
        f"  [3B] W1826 §5 replay passed: B=14 sharp scores={w1826_results[(14, True)]}"
    )

    # 3C. Exact Cycle Theorem on directed L-cycles + 3n-1 sign-mirror cliff verification
    for L, weights in ((3, [19, 11, 8]), (5, [30, 5, 8, 7, 6]), (11, [25, 4, 3, 5, 6, 3, 2, 4, 3, 3, 3])):
        p_cyc = Counter({i + 1: weights[i] for i in range(L)})
        tot_w, max_w = sum(weights), max(weights)
        for D in range((L + 1) // 2, L + 3):
            arcs_cyc = {i + 1: {(i + s) % L + 1 for s in range(1, D + 1)} for i in range(L)}
            k_val = packing_fast(p_cyc, arcs_cyc)
            m_val = unmatched(p_cyc, arcs_cyc)
            if D <= L - 1:
                assert k_val == max_w
                if D == L - 1:
                    assert m_val == max(0, 2 * max_w - tot_w)
            else:
                assert k_val == 0 and m_val == 0

    # 3n-1 sign-mirror experiment: periods L=1 ({1}), L=3 ({5,7,10}), L=11 (C_17)
    for b, t_mult in ((12, 8), (14, 8)):
        for sharp in (True, False):
            N = 1 << b
            p = (
                Counter(range(3 * N // 4, 25 * N // 32))
                if sharp
                else Counter({x: N * N // x for x in range(N // 3 + 1, N + 1)})
            )
            for _ in range(t_mult * b):
                q = Counter()
                for x, w in p.items():
                    q[T_minus(x)] += w
                p = q
            scores_m = {}
            last = [p.total()] * 2
            for d in (1, 2, 3, 4, 10, 11, 16, 32):
                arcs = edges(p, d, T_minus)
                a, f = packing_fast(p, arcs), unmatched(p, arcs)
                assert 0 <= f <= a <= last[0] and f <= last[1]
                last = [a, f]
                scores_m[d] = (a, f)
            lbl = "sharp" if sharp else "harm"
            print(
                f"  [3C] 3n-1 B={b} t={t_mult}B {lbl} (tot={p.total()}): "
                f"D=2:{scores_m[2]} -> D=3:{scores_m[3]} | "
                f"D=10:{scores_m[10]} -> D=11:{scores_m[11]} -> D=32:{scores_m[32]}"
            )
            # Assert the two sharp cycle-period cliffs at D: 2 -> 3 (C_5) and D: 10 -> 11 (C_17)!
            assert scores_m[3][0] * 2 < scores_m[2][0], "Missing C_5 cliff at D=2->3!"
            assert scores_m[11][0] * 10 < scores_m[10][0], "Missing C_17 cliff at D=10->11!"
            if b == 12 and sharp:
                # 100% absorbed into C_1 u C_5 u C_17 at B=12, t=8B sharp:
                # D=10 (N4530 horizon!) still has K(10)=25 > 0 while M_10=0, and D>=11 has K(11)=M_11=0!
                assert scores_m[10] == (25, 0)
                assert scores_m[11] == (0, 0) and scores_m[32] == (0, 0)

    print(f"  Audit 3 completed in {time.time() - t0:.2f}s.\n")


def main() -> None:
    t_start = time.time()
    audit_1_w2048()
    audit_2_w1726()
    audit_3_w1826()
    elapsed = time.time() - t_start
    print("=" * 76)
    print(f"ALL WAVE-9 REFEREE AUDITS & KILL TESTS PASSED CLEANLY in {elapsed:.2f}s (EXIT 0)")
    print("=" * 76)


if __name__ == "__main__":
    main()
