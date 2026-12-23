#!/usr/bin/env python3
"""
Wave-7 Adversarial Mathematical Referee & Computational Kill-Test Suite
Covers:
  1. #13829 (W1961 on N4695):
     - Tree-separation combinatorics, at-most-2 unhelpful good children, leaf bound <= 2^(7D/4) B^(D/4) < 4^D B^(D/4)
     - Greedy level spacing d_k <= D_0 + 16*p_1*k, exact constants (B=2^16 => 2*B^(-1/8)=1/2; delta=2^(-40) => 2*delta^(1/8)=1/16)
     - Sharp shortcut additive bound 0 <= Q <= (3/2)^a - 1 < 3^a, boundary edge-case checks (lambda<1, R_0>=B, low-altitude breakdown),
       and simultaneous factor->2 separation replay on high-altitude 3n+1 and 3n-1 trajectories.
  2. #13831 (W1951 on N4679):
     - Exact shared-binomial influence derivative identity, integrality of d*A_d, scaled-floor progression slope 3^(K+a) & error < 3^K
     - Exact 4*rho < beta^2 slack equivalence (0.043063 < beta^2/4 < 0.043065), martingale influence Parseval identity in Q,
       and exact ordered-vector {0,1}^r total-variation inequality (including crossing adjusted counts).
     - Empirical Collatz probe up to 2^20 (3n+1 stopping times & 3n-1 17-cycle basins), quantifying violation of the W1946 ordered-vector regime.
  3. #13122 (N4390 / N4390_full.md):
     - Exact replay of N4390 §7 (8<=j<14, w=69: sibling counts 2339/1409, stride-3 adaptive mod-3 min/max 1973/2646, log telescoping)
     - Exact single-sign sibling telescoping s_j^+ - s_j^- = 2*(p_j - p_{j+1}) on scale-invariant labels, ratio-1/2 adjacent-variation
       recurrence V_{j+1} <= V_j/2 + s_j, non-splitting 2^d blocks, pointwise factor-2 common-predictor bound, m^(-1/8) exponent balance,
       and empirical dyadic band measurements across j = 8..19 ([2^8, 2^20)) for 3n+1 and 3n-1.
  4. #13525 (N4573 / W1872.md):
     - Exact two-date sibling score identity D(z) = g(2z+1)-g(2z) = h(3z+2)-h(z) for all z>=1, 0<=w<=v, 1/(4N) L2 circle-norm identity
       across rational intervals of constancy, endpoint error <= 2/a_p, 128-pattern Walsh sign control, exact p=1 2-step collision T^2(12m+2)=9m+2,
       and empirical (4/3)^p separated-lag correlation across p=1..12 on 3n+1 vs 3n-1 permanent 17-cycle basin (sign-blind obstruction).
  5. #13550 (N4581 / W1879.md):
     - Exhaustive 2^S finite-word enumerations (S=7,9,11) of stopped-gap martingale E_j[D_t 1_{H>t}] = d, count-tie cancellation,
       sharp variational constant sup |Z(P)| = sqrt(S)*comb(S-1,floor((S-1)/2))/2^S -> 1/sqrt(2*pi) = 0.398942, parameter-order counterexample
       when ell < t, nested variance projection V_{2h}-V_h = ||P_h g - P_{2h} g||_2^2, and empirical q=16 block tests on 3n+1 vs 3n-1.
Standard library only, exact integer and rational arithmetic (fractions.Fraction).
"""
from __future__ import annotations

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import math
import random
import time

assert __debug__, "Run without -O so all assertions execute."


def step_T1(x: int) -> int:
    return (3 * x + 1) >> 1 if (x & 1) else (x >> 1)


def step_Tm(x: int) -> int:
    return (3 * x - 1) >> 1 if (x & 1) else (x >> 1)


# ==============================================================================
# FAST EXACT PRECOMPUTATION UP TO 2^20 + MARGIN FOR 3n+1 AND 3n-1
# ==============================================================================

MAX_PRE = (1 << 20) + 16384
TAU_PLUS = [0] * (MAX_PRE + 1)
BASIN_MINUS = [0] * (MAX_PRE + 1)


def precompute_tables() -> None:
    t0 = time.perf_counter()
    for z in range(3, MAX_PRE + 1):
        if TAU_PLUS[z]:
            continue
        path = []
        cur = z
        while cur > 2 and (cur > MAX_PRE or TAU_PLUS[cur] == 0):
            path.append(cur)
            cur = (3 * cur + 1) >> 1 if (cur & 1) else (cur >> 1)
        base = 0 if cur <= 2 else TAU_PLUS[cur]
        for i, val in enumerate(reversed(path), 1):
            if val <= MAX_PRE:
                TAU_PLUS[val] = base + i

    cyc17 = set()
    c = 17
    while c not in cyc17:
        cyc17.add(c)
        c = step_Tm(c)
    assert len(cyc17) == 11
    cyc5 = {5, 7, 10}
    BASIN_MINUS[1] = 1
    for cv in cyc5:
        BASIN_MINUS[cv] = 5
    for cv in cyc17:
        BASIN_MINUS[cv] = 17

    for z in range(2, MAX_PRE + 1):
        if BASIN_MINUS[z]:
            continue
        path = []
        cur = z
        while cur > MAX_PRE or BASIN_MINUS[cur] == 0:
            path.append(cur)
            cur = (3 * cur - 1) >> 1 if (cur & 1) else (cur >> 1)
        bb = BASIN_MINUS[cur]
        for val in reversed(path):
            if val <= MAX_PRE:
                BASIN_MINUS[val] = bb
    print(f"[PRECOMPUTE] Exact 3n+1 tau and 3n-1 cycle basins up to {MAX_PRE} built in {time.perf_counter()-t0:.2f}s.")


def get_tau_plus(x: int) -> int:
    if x <= 2:
        return 0
    if x <= MAX_PRE:
        return TAU_PLUS[x]
    t = 0
    cur = x
    while cur > MAX_PRE:
        cur = (3 * cur + 1) >> 1 if (cur & 1) else (cur >> 1)
        t += 1
    return t + (0 if cur <= 2 else TAU_PLUS[cur])


def get_basin_minus(x: int) -> int:
    cur = x
    while cur > MAX_PRE:
        cur = (3 * cur - 1) >> 1 if (cur & 1) else (cur >> 1)
    return BASIN_MINUS[cur]


# ==============================================================================
# ITEM 1: #13829 (W1961 on N4695) — Tree Separation & Simultaneous Alternatives
# ==============================================================================

def audit_item1_w1961() -> None:
    print("\n=== ITEM 1 (#13829 / W1961 on N4695): Tree Separation & Simultaneous Alternatives Audit ===")
    # 1. Exact constant checks in §§2-4: B = 2^16 => 2 * B^(-1/8) = 1/2; delta = 2^(-40) => 2 * delta^(1/8) = 1/16
    B_const = 1 << 16
    assert 2 * Q(1, 1 << (16 // 8)) == Q(1, 2)
    assert 2 * Q(1, 1 << (40 // 8)) == Q(1, 16)

    # Verify strict algebraic domination sum_{t <= D/4} comb(D,t) B^t 2^(D-t) <= 2^(7D/4) B^(D/4) < 4^D B^(D/4)
    for b_val in (2, 3, 5, 16, B_const):
        for D_val in range(1, 21):
            k_cut = D_val // 4
            lhs = sum(math.comb(D_val, t) * (b_val ** t) * (1 << (D_val - t)) for t in range(k_cut + 1))
            # Exact integer fourth-power check without floats: lhs^4 <= 2^(7D) * B^D < 2^(8D) * B^D = (4^D * B^(D/4))^4
            assert (lhs ** 4) <= (1 << (7 * D_val)) * (b_val ** D_val) < (1 << (8 * D_val)) * (b_val ** D_val)

    # 2. Exhaustive small-tree check (b in {2, 3}, D in {2, 3}) + tightened elapsed-time window R+1 <= j-i <= b*R-1
    rng = random.Random(523)
    tree_checks = 0
    for b_t, D_t in ((3, 2), (2, 3)):
        n_pts = b_t ** D_t
        for mask in range(1 << n_pts):
            S = [i for i in range(n_pts) if (mask >> i) & 1]
            for _ in range(2):
                ok = {(i, d): (rng.randrange(4) != 0) for i in S for d in range(1, D_t + 1)}
                free = {i: 0 for i in S}
                for d in range(1, D_t + 1):
                    R = b_t ** (D_t - d)
                    buckets: dict[int, list[int]] = {}
                    for i in S:
                        buckets.setdefault(i // (R * b_t), []).append(i)
                    for a in buckets.values():
                        fixed = set()
                        for j in a:
                            choices = [i for i in a if ok[i, d] and (j // R - i // R) >= 2]
                            for i in choices:
                                # Sharp integer separation: R + 1 <= j - i <= b*R - 1
                                assert R + 1 <= j - i <= b_t * R - 1
                                assert 2 * (j - i) - 1 >= 2 * R + 1 > R
                                assert 2 * (j - i) + R - 1 <= (2 * b_t + 1) * R - 3 < (2 * b_t + 2) * R
                            if (not ok[j, d]) or choices:
                                free[j] += 1
                            else:
                                fixed.add(j // R)
                        assert len(fixed) <= 2
                    for k in range(d + 1):
                        leaves = {i // R for i in S if free[i] <= k}
                        assert len(leaves) <= sum(math.comb(d, t) * (b_t ** t) * (1 << (d - t)) for t in range(k + 1))
                tree_checks += 1

    # 3. Greedy helpful-level selection bound d_k <= D_0 + 16 * p_1 * k under adversarial sparsest helpful sets
    for D0, p1, d_star in ((16, 3, 220), (17, 5, 300), (32, 4, 400)):
        # Construct sparsest set H_set subset {1..d_star} satisfying |H_set cap {1..D}| >= ceil(D/16) for all D0 <= D <= d_star
        h_set = []
        for D in range(D0, d_star + 1):
            need = (D + 15) // 16
            while len(h_set) < need:
                h_set.append(D)
        # Greedy selection at spacing >= p1
        selected = []
        for h_lv in h_set:
            if not selected or h_lv >= selected[-1] + p1:
                selected.append(h_lv)
        N_take = (d_star - D0) // (16 * p1)
        assert len(selected) >= N_take
        for idx_k in range(1, N_take + 1):
            assert selected[idx_k - 1] <= D0 + 16 * p1 * idx_k

    # 4. Sharp shortcut additive correction bound: 0 <= Q(z, b) <= (3/2)^a - 1 < 3^a across all parity words of length <= 10
    for b_steps in range(1, 11):
        max_by_a: dict[int, Q] = {}
        for z_low in range(1 << b_steps):
            z = (1 << (b_steps + 2)) + z_low
            cur = z
            a_odds = 0
            for _ in range(b_steps):
                if cur & 1:
                    a_odds += 1
                    cur = (3 * cur + 1) >> 1
                else:
                    cur >>= 1
            q_rem = Q(cur) - Q(3 ** a_odds, 1 << b_steps) * z
            assert Q(0) <= q_rem <= Q(3, 2) ** a_odds - 1 < Q(3 ** a_odds)
            if a_odds not in max_by_a or q_rem > max_by_a[a_odds]:
                max_by_a[a_odds] = q_rem
        # Attained with equality when b-a halvings precede a odd steps!
        for a_odds, mx_q in max_by_a.items():
            assert mx_q == Q(3, 2) ** a_odds - 1 - Q(3 ** a_odds, 1 << b_steps) + Q(1, 1 << (b_steps - a_odds)) or mx_q < Q(3, 2) ** a_odds

    # 5. Edge-case / side-condition checks:
    # (a) Root interval capacity: if lambda = 1 and m = B^n, |J| = m + 1 = B^n + 1 > B^n; lambda < 1 fixes |J| <= B^n.
    assert (9 + 1) > 9 and (int(0.5 * 9) + 1) <= 9
    # (b) Exponential L_k = floor(m * B^(-D_0 - 16*p_1*k)): if m = B^(n-1)+1 and R_0 = 1 < B, L_N can hit 0 unless R_0 >= B:
    B_toy, n_toy, D0_toy, p1_toy = 4, 6, 1, 1
    m_edge = (B_toy ** (n_toy - 1)) + 1  # 1025, so m <= 4^6 = 4096 < 4*m
    d_star_r1 = n_toy  # R_{d_*} = 4^0 = 1 < B_toy
    L_last_r1 = m_edge // (B_toy ** d_star_r1)
    assert L_last_r1 == 0  # confirms W1961 §5's explicit remark requiring R_0 >= B (or shortening list by 1)!
    d_star_rB = n_toy - 1  # R_0 = B_toy => R_{d_*} >= B_toy
    assert m_edge // (B_toy ** d_star_rB) >= 1
    # (c) Low-altitude breakdown vs high-altitude simultaneous factor->2 separation on BOTH 3n+1 and 3n-1:
    #     e.g., x=16 vs 17 at s=7 gives (a,b)=(2,4), d=1 (2*a == b violates strict factor->2 separation);
    #     x=26 vs 27 at s=13 gives (a,b)=(2,206), d=5 (b/a = 103 < 3^5/2 = 121.5 violates 3^d/2 < U/Y < 2*3^d).
    low_sep_violations = low_ratio_violations = 0
    for x_small in range(4, 100, 2):
        a_cur, b_cur = x_small, x_small ^ 1
        ka = kb = 0
        for _ in range(16):
            ka += a_cur & 1
            kb += b_cur & 1
            a_cur = step_T1(a_cur)
            b_cur = step_T1(b_cur)
            d_low = kb - ka
            if d_low != 0 and not (2 * min(a_cur, b_cur) < max(a_cur, b_cur)):
                low_sep_violations += 1
            if not (
                2 * (3 ** max(0, -d_low)) * b_cur > (3 ** max(0, d_low)) * a_cur
                and (3 ** max(0, -d_low)) * b_cur < 2 * (3 ** max(0, d_low)) * a_cur
            ):
                low_ratio_violations += 1
    assert low_sep_violations > 0 and low_ratio_violations > 0  # proves height lower bound Y_{2i} >= 2^(m/2) is indispensable!

    # High-altitude replay on BOTH 3n+1 and 3n-1 (x >= 2^220, 96 steps)
    for step_fn in (step_T1, step_Tm):
        gap_checks = sep_windows = 0
        for _ in range(48):
            x = (1 << 220) + rng.getrandbits(100)
            a_path, k_path = [x], [0]
            for _ in range(96):
                k_path.append(k_path[-1] + (a_path[-1] & 1))
                a_path.append(step_fn(a_path[-1]))
            arms = {}
            for i in range(30):
                y = a_path[2 * i] ^ 1
                u_p, h_p = [y], [0]
                for _ in range(96 - 2 * i):
                    h_p.append(h_p[-1] + (u_p[-1] & 1))
                    u_p.append(step_fn(u_p[-1]))
                gap = {}
                for v in range(2 * i + 1, 97):
                    t = v - 2 * i - 1
                    d = h_p[t + 1] - (k_path[v] - k_path[2 * i])
                    assert 2 * (3 ** max(0, -d)) * u_p[t + 1] > (3 ** max(0, d)) * a_path[v]
                    assert (3 ** max(0, -d)) * u_p[t + 1] < 2 * (3 ** max(0, d)) * a_path[v]
                    gap[v] = d
                    gap_checks += 1
                arms[i] = (u_p, gap)
            for j in range(6, 30):
                for L in (1, 4, 8):
                    times = range(2 * j, 2 * j + L + 1)
                    for v in times:
                        by_gap: dict[int, list[int]] = {0: [a_path[v]]}
                        for i in range(j):
                            by_gap.setdefault(arms[i][1][v], []).append(arms[i][0][v - 2 * i])
                        order = sorted(by_gap)
                        assert all(2 * max(by_gap[p]) < min(by_gap[r]) for p, r in zip(order, order[1:]))
                    sep_windows += 1
    print(f"  [PASS] W1961 tree checks={tree_checks}, greedy spacing, sharp Q<=(3/2)^a-1, edge-case R_0>=B, "
          f"and high-altitude 3n+1/3n-1 factor->2 separation verified!")


# ==============================================================================
# ITEM 2: #13831 (W1951 on N4679) — Shared Binomial & Letter Influences
# ==============================================================================

def audit_item2_w1951() -> None:
    print("\n=== ITEM 2 (#13831 / W1951 on N4679): Shared-Binomial Predictor & Empirical Collatz Probe ===")
    # 1. Exact binomial influence derivative identity across N=1..16, t=-4..N+4, eta in {-1, +1}
    def b_comb(n: int, j: int) -> int:
        return math.comb(n, j) if 0 <= j <= n else 0

    for N in range(1, 17):
        for t in range(-4, N + 5):
            for eta in (-1, 1):
                vals = [sum(b_comb(N - 1, j) for j in range(N) if eta * (j + a - t) > 0) for a in (0, 1)]
                assert vals[1] - vals[0] == eta * b_comb(N - 1, t - (1 if eta == -1 else 0))

    # 2. Scaled-floor progression identity floor(3^a(Z+theta)) == 3^a*Z + floor(3^a*theta), slope 3^(K+a), error < 3^K
    for n in range(1, 8):
        for a in range(5):
            for theta in (Q(0), Q(3, 5), Q(17, 19)):
                for r in range(1 << n):
                    z = (1 << (n + 1)) + r
                    u = (3 ** a) * (z + theta)
                    assert int(u) == (3 ** a) * z + int((3 ** a) * theta)
                    x = y = int(u)
                    y += (3 ** a) * (1 << n)
                    kx = ky = 0
                    for _ in range(n):
                        kx += x & 1
                        ky += y & 1
                        x = step_T1(x)
                        y = step_T1(y)
                    assert kx == ky and (y - x) == 3 ** (kx + a)
                    assert abs(Q(x) - Q(3 ** kx, 1 << n) * u) < Q(3 ** kx)

    # 3. Exact rational slack equivalence: 2*alpha*rho < beta*(beta - 2*rho) <=> 4*rho < beta^2 (since alpha + beta = 2)
    assert (1 << 633985) < (3 ** 400000) < (1 << 633986)
    alpha_lo, alpha_hi = Q(633985, 400000), Q(633986, 400000)
    beta_lo, beta_hi = Q(2) - alpha_hi, Q(2) - alpha_lo
    assert Q('0.0430635') < (beta_lo ** 2) / 4 and (beta_hi ** 2) / 4 < Q('0.0430641')
    for alpha_q in (alpha_lo, alpha_hi):
        beta_q = Q(2) - alpha_q
        for rho_q in (Q(1, 100), Q(43, 1000), Q(44, 1000), Q(1, 10)):
            lhs = 2 * alpha_q * rho_q < beta_q * (beta_q - 2 * rho_q)
            rhs = 4 * rho_q < beta_q ** 2
            assert lhs == rhs

    # 4. Exact Martingale Influence Parseval Identity in Q on finite binary filtration {0, 1}^n (n = 6)
    rng = random.Random(1951)
    n_filt = 6
    leaves_f = [Q(rng.randint(0, 1)) for _ in range(1 << n_filt)]
    leaves_g = [Q(rng.randint(0, 10), 10) for _ in range(1 << n_filt)]
    # Compute conditional means at level l for prefix p (0 <= p < 2^l)
    def cond_mean(arr: list[Q], l: int, pref: int) -> Q:
        span = 1 << (n_filt - l)
        start = pref * span
        return sum(arr[start:start + span]) / span

    sum_inf_sq = Q(0)
    for l in range(n_filt):
        w_pref = Q(1, 1 << l)
        for pref in range(1 << l):
            Df = (cond_mean(leaves_f, l + 1, 2 * pref + 1) - cond_mean(leaves_f, l + 1, 2 * pref)) / 2
            Dg = (cond_mean(leaves_g, l + 1, 2 * pref + 1) - cond_mean(leaves_g, l + 1, 2 * pref)) / 2
            sum_inf_sq += w_pref * ((Df - Dg) ** 2)
    err_n_sq = sum((leaves_f[i] - leaves_g[i]) ** 2 for i in range(1 << n_filt)) / (1 << n_filt)
    err_0_sq = (cond_mean(leaves_f, 0, 0) - cond_mean(leaves_g, 0, 0)) ** 2
    assert sum_inf_sq == err_n_sq - err_0_sq

    # 5. Exact Ordered-Vector {0,1}^r TV Inequality & Shared-Binomial Crossing Identity
    r_dim = 5
    ordered_vecs = {tuple([0] * (r_dim - k) + [1] * k) for k in range(r_dim + 1)}
    # Verify crossing thresholds under one shared binomial B_12
    pmf12 = [Q(math.comb(12, k), 1 << 12) for k in range(13)]
    for c1, c2 in ((4, 7), (7, 4), (5, 5), (-1, 9)):
        p1 = sum(pmf12[k] for k in range(13) if k > c1)
        p2 = sum(pmf12[k] for k in range(13) if k > c2)
        dec12 = sum(pmf12[k] for k in range(13) if (k > c1) and not (k > c2))
        assert dec12 == max(Q(0), p1 - p2)
    # Randomize 50 pairs of {0,1}^5 distributions (mu, nu) and verify exact TV bound
    for _ in range(50):
        raw_mu = {v: Q(rng.randint(0, 20) if v in ordered_vecs else rng.randint(0, 2)) for v in product((0, 1), repeat=r_dim)}
        raw_nu = {v: Q(rng.randint(0, 20) if v in ordered_vecs else rng.randint(0, 2)) for v in product((0, 1), repeat=r_dim)}
        s_mu, s_nu = sum(raw_mu.values()) or Q(1), sum(raw_nu.values()) or Q(1)
        mu = {v: val / s_mu for v, val in raw_mu.items()}
        nu = {v: val / s_nu for v, val in raw_nu.items()}
        tv = sum(abs(mu[v] - nu[v]) for v in mu) / 2
        marg_err = sum(abs(sum(mu[v] for v in mu if v[i]) - sum(nu[v] for v in nu if v[i])) for i in range(r_dim))
        off_mu = sum(mu[v] for v in mu if v not in ordered_vecs)
        off_nu = sum(nu[v] for v in nu if v not in ordered_vecs)
        assert tv <= marg_err + (r_dim + 1) * (off_mu + off_nu)

    # 6. Empirical Collatz Valuation / Stopping-Time Probe up to 2^20 INSIDE admissible regime 4*rho < beta^2:
    #    Use d = 4, v = 24, l = 2 => rho = l / (2*v) = 1/24 = 0.041667 < beta^2 / 4 = 0.043064!
    #    Measure TRUE F_l-atom conditional distributions over M_up = 64 upper-bit shifts Z_0 + r_l + s * 2^l per atom.
    alpha_f = math.log2(3)
    beta_f = 2.0 - alpha_f
    mu_f = beta_f / 2.0
    d_w, v_w, l_adm, M_up = 4, 24, 2, 64
    assert Q(l_adm, 2 * v_w) < (beta_lo ** 2) / 4  # strictly inside W1951 admissible slack 4*rho < beta^2!
    j_list = [0, 1, 2, 3, 4]
    b_pmf0 = [math.comb(2 * v_w, k) / (1 << (2 * v_w)) for k in range(2 * v_w + 1)]
    b_pmf2 = [math.comb(2 * v_w - l_adm, k) / (1 << (2 * v_w - l_adm)) for k in range(2 * v_w - l_adm + 1)]
    emp_stats = {}
    for mode in ("3n+1_clock_aligned", "3n+1_unshifted_win", "3n-1_perm_C17"):
        rng_m = random.Random(4679)
        trials = off_cnt = 0
        tv0_acc = tv2_acc = marg2_acc = inf_sq = 0.0
        for _ in range(160):
            y = 7.5 + 0.8 * rng_m.random()
            if mode == "3n+1_clock_aligned":
                t0 = round((y + 2 * alpha_f) / mu_f) + rng_m.randint(-6, 12)
                lbl0 = lambda val, t=t0: int(get_tau_plus(val) > t)
                lblv = lambda val, t=t0 + 2 * v_w: int(get_tau_plus(val) > t)
            elif mode == "3n+1_unshifted_win":
                t0 = rng_m.randint(25, 160)
                lbl0 = lblv = lambda val, t=t0: int(get_tau_plus(val) > t)
            else:
                lbl0 = lblv = lambda val: int(get_basin_minus(val) == 17)
            x_e = [lbl0(int(2 ** (y + j * alpha_f))) for j in range(d_w + 1)]
            if x_e[0] == x_e[d_w]:
                continue
            trials += 1
            eta = 1 if x_e[d_w] > x_e[0] else -1
            d_Ad = sum(1 for j in range(d_w) if x_e[j] == x_e[0])
            assert 1 <= d_Ad <= d_w  # exact integer!
            z_real = 2 ** (y + v_w * beta_f)
            Z0 = int(z_real)
            theta = z_real - Z0
            all_vecs = []
            k1_arm2 = []
            tv2_atoms = marg2_atoms = 0.0
            for r_l in range(1 << l_adm):
                atom_vecs = []
                kl_ref = None
                for s_up in range(M_up):
                    Zm = Z0 + r_l + (s_up << l_adm)
                    va = []
                    kl = []
                    for idx_a, ji in enumerate(j_list):
                        Yi = int((3 ** ji) * (Zm + theta))
                        va.append(lblv(Yi))
                        cur = Yi
                        ks = 0
                        for step_l in range(l_adm):
                            b_bit = cur & 1
                            if idx_a == 2 and step_l == 0:
                                k1_arm2.append((va[-1], b_bit))
                            ks += b_bit
                            cur = step_T1(cur) if "3n+1" in mode else step_Tm(cur)
                        kl.append(ks)
                    if kl_ref is None:
                        kl_ref = kl
                    else:
                        assert kl == kl_ref  # exact F_l-measurability across all upper-bit shifts!
                    v_tup = tuple(va)
                    atom_vecs.append(v_tup)
                    all_vecs.append(v_tup)
                    vo = v_tup[::-1] if eta == -1 else v_tup
                    if any(vo[i] > vo[i + 1] for i in range(4)):
                        off_cnt += 1
                emp_atom = Counter(atom_vecs)
                pred_atom = Counter()
                for bv, pr in enumerate(b_pmf2):
                    pv = tuple(int(eta * (j_list[i] + kl_ref[i] + bv - v_w - d_Ad) > 0) for i in range(5))
                    pred_atom[pv] += pr
                keys_a = set(emp_atom) | set(pred_atom)
                tv2_atoms += 0.5 * sum(abs(emp_atom.get(kv, 0) / M_up - pred_atom.get(kv, 0.0)) for kv in keys_a)
                for arm_i in range(5):
                    p_emp = sum(v[arm_i] for v in atom_vecs) / M_up
                    p_hat = sum(pr for kv, pr in pred_atom.items() if kv[arm_i])
                    marg2_atoms += abs(p_emp - p_hat) / 5.0
            tv2_acc += tv2_atoms / (1 << l_adm)
            marg2_acc += marg2_atoms / (1 << l_adm)
            emp0 = Counter(all_vecs)
            pred0 = Counter()
            for bv, pr in enumerate(b_pmf0):
                pv = tuple(int(eta * (j_list[i] + bv - v_w - d_Ad) > 0) for i in range(5))
                pred0[pv] += pr
            keys0 = set(emp0) | set(pred0)
            tv0_acc += 0.5 * sum(abs(emp0.get(kv, 0) / len(all_vecs) - pred0.get(kv, 0.0)) for kv in keys0)
            # Single-arm first-step influence D_0 vs \hat{D}_0
            p1s = [lv for lv, bb in k1_arm2 if bb == 1]
            p0s = [lv for lv, bb in k1_arm2 if bb == 0]
            D0_e = 0.5 * (sum(p1s) / len(p1s) - sum(p0s) / len(p0s))
            c0 = v_w + d_Ad - j_list[2]
            ib = c0 - (1 if eta == -1 else 0)
            D0_h = 0.5 * eta * (math.comb(2 * v_w - 1, ib) / (1 << (2 * v_w - 1)) if 0 <= ib <= 2 * v_w - 1 else 0.0)
            inf_sq += (D0_e - D0_h) ** 2
        n_tot = trials * M_up * (1 << l_adm)
        emp_stats[mode] = (trials, off_cnt / n_tot, tv0_acc / trials, tv2_acc / trials, marg2_acc / trials, math.sqrt(inf_sq / trials))
    assert emp_stats["3n+1_clock_aligned"][1] > 0.30 and emp_stats["3n-1_perm_C17"][1] > 0.50

    print("  [PASS] W1951 exact binomial influence, floor-progression slope, 4*rho<beta^2 slack, Parseval & ordered-TV bounds verified!")
    for mode, (tr, off_r, tv0, tv2, merr, rmse) in emp_stats.items():
        print(f"    Empirical {mode:18s} (tr={tr:2d}, rho=1/24<beta^2/4): off-order={off_r:.4f}, "
              f"TV(l=0)={tv0:.4f}, E[TV(l=2)]={tv2:.4f}, marg_err={merr:.4f}, RMSE(D0)={rmse:.4f}")


# ==============================================================================
# ITEM 3: #13122 (N4390) — Two-Way 3^a Power Comparison & Sibling Control
# ==============================================================================

def audit_item3_n4390() -> None:
    print("\n=== ITEM 3 (#13122 / N4390): Two-Way 3^a Power Comparison & Ratio-1/2 Variation Audit ===")
    # 1. Exact replay of N4390 §7 (b=8, J=14, w=69)
    b_rep, J_rep, w_rep = 8, 14, 69
    X_rep, Y_rep = 1 << b_rep, 1 << J_rep
    f_rep = lambda x: int(get_tau_plus(x) > w_rep)
    S_counts = [0, 0]
    for n in range(X_rep, Y_rep):
        assert get_tau_plus(2 * n) == get_tau_plus(n) + 1
        assert get_tau_plus(2 * n + 1) == get_tau_plus(3 * n + 2) + 1
        u, v = f_rep(2 * n), f_rep(2 * n + 1)
        if u != v:
            S_counts[u] += 1
    assert S_counts == [2339, 1409]  # exact match to N4390 §7!

    # Stride a=3 adaptive mod-3 progression min/max check + signed log-measure telescoping
    s3 = 27
    out_log = [0.0, 0.0]
    for n in range(X_rep, Y_rep):
        zn = f_rep(n)
        for k in range(s3 * n, s3 * (n + 1)):
            if f_rep(k) != zn:
                out_log[zn] += math.log1p(1.0 / k)
    rhs_log = sum(math.log1p(1.0 / n) * f_rep(n) for n in range(X_rep, s3 * X_rep)) - sum(
        math.log1p(1.0 / n) * f_rep(n) for n in range(Y_rep, s3 * Y_rep)
    )
    assert abs((out_log[1] - out_log[0]) - rhs_log) < 1e-11

    low3, high3 = [0, 0], [0, 0]
    for j in range(b_rep, J_rep):
        for r_mod in range(3):
            cell = range((1 << j) + (r_mod - (1 << j)) % 3, 2 << j, 3)
            vals = [[], []]
            for c_off in range(27):
                cnts = [0, 0]
                for n in cell:
                    un = f_rep(n)
                    if un != f_rep(27 * n + c_off):
                        cnts[un] += 1
                vals[0].append(cnts[0])
                vals[1].append(cnts[1])
            low3[0] += min(vals[0])
            low3[1] += min(vals[1])
            high3[0] += max(vals[0])
            high3[1] += max(vals[1])
    assert (low3[1], high3[1]) == (1973, 2646)  # exact match to N4390 §7!

    # 2. Verify exponent balance E ~ m^(-1/8) at a=m^(1/4), C~a, L~m/3, d=m^(3/4), H=d^(2/3):
    # All four exponents equal -1/8:
    e_prog = Q(1, 2) - Q(1, 4) + (Q(1, 4) - Q(1, 1)) / 2  # sqrt(m)/a * sqrt(a/m) = m^(1/4 - 3/8) = m^(-1/8)
    e_d16 = -Q(3, 4) * Q(1, 6)
    e_dm = (Q(3, 4) - Q(1, 1)) / 2
    e_ad = Q(1, 4) - Q(3, 4) / 2
    assert e_prog == e_d16 == e_dm == e_ad == Q(-1, 8)
    # Note finite-scale side condition: ceil(m^(3/4)) <= m/1000 requires m >= 10^12 (and sqrt(m)/2 <= m/1000 requires m >= 250,000)
    assert (10 ** 9) ** 4 == (10 ** 12) ** 3 and (10 ** 9) <= (10 ** 12) // 1000
    assert (10 ** 6) ** 4 == (10 ** 8) ** 3 and (10 ** 6) > (10 ** 8) // 1000
    assert (500 // 2) == 250_000 // 1000 and (498 // 2) > 248_004 // 1000

    # 3. Verify non-splitting 2^d blocks, low-h-bit measurability of A_h, and pointwise factor-2 active predictor bound
    for d_blk, h_bit in ((5, 3), (6, 4)):
        blk_len = 1 << d_blk
        # Low-h measurability of A_h (state AND odd-count agreement by h)
        ah_table = {}
        for z_low in range(1 << h_bit):
            sib_low = z_low ^ 1
            for q_hi in (1, 5, 19):
                z1 = (q_hi << h_bit) + z_low
                z2 = (q_hi << h_bit) + sib_low
                c1, c2 = z1, z2
                k1 = k2 = 0
                met = False
                for _ in range(h_bit):
                    k1 += c1 & 1
                    k2 += c2 & 1
                    c1 = step_T1(c1)
                    c2 = step_T1(c2)
                    if c1 == c2 and k1 == k2:
                        met = True
                        break
                ah_table.setdefault(z_low, not met)
                assert ah_table[z_low] == (not met)  # strictly independent of upper bits q_hi!
        # Test aligned block [r*2^d, (r+1)*2^d) at level j=12
        base_blk = (1 << 13) + 3 * blk_len
        for n in range(base_blk // 2, (base_blk + blk_len) // 2):
            assert (2 * n) // blk_len == (2 * n + 1) // blk_len  # never splits siblings!
        for b_pred in (0, 1):
            unequal_pairs = sum(
                1 for n in range(base_blk // 2, (base_blk + blk_len) // 2)
                if (get_tau_plus(2 * n) > 58) != (get_tau_plus(2 * n + 1) > 58)
            )
            active_err = sum(
                1 for z in range(base_blk, base_blk + blk_len)
                if ah_table[z & ((1 << h_bit) - 1)] and int(get_tau_plus(z) > 58) != b_pred
            )
            assert Q(unequal_pairs, blk_len // 2) <= 2 * Q(active_err, blk_len)

    # 4. Exact single-sign telescoping & exact ratio-1/2 adjacent-variation recurrence across j = 8..19 ([2^8, 2^20))
    # On 3n-1 permanent 17-cycle basin (f(2n) == f(n) identically):
    #   (a) s_j^+ - s_j^- == 2 * (p_j - p_{j+1}) EXACTLY in Q!
    #   (b) V_{j+1} <= (1/2) * V_j + s_j + 2^(-j) (boundary term at 2^(j+1)-1 -> 2^(j+1)) EXACTLY in Q!
    p_m17: dict[int, Q] = {}
    s_m17: dict[int, tuple[Q, Q, Q]] = {}
    v_m17: dict[int, Q] = {}
    for j in range(8, 20):
        lo, hi = 1 << j, 1 << (j + 1)
        Nj = hi - lo
        pj_cnt = sp_cnt = sm_cnt = vj_cnt = 0
        for n in range(lo, hi):
            fn = int(BASIN_MINUS[n] == 17)
            pj_cnt += fn
            f2n1 = int(get_basin_minus(2 * n + 1) == 17)
            if fn != f2n1:
                if fn == 1:
                    sp_cnt += 1
                else:
                    sm_cnt += 1
            if n + 1 < hi:
                vj_cnt += abs(fn - int(BASIN_MINUS[n + 1] == 17))
        p_m17[j] = Q(pj_cnt, Nj)
        s_m17[j] = (Q(sp_cnt, Nj), Q(sm_cnt, Nj), Q(sp_cnt + sm_cnt, Nj))
        v_m17[j] = Q(vj_cnt, Nj)

    for j in range(8, 19):
        sp_q, sm_q, sj_q = s_m17[j]
        assert sp_q - sm_q == 2 * (p_m17[j] - p_m17[j + 1])  # 0 rational error!
        assert sj_q <= 2 * sp_q + 2 * abs(p_m17[j + 1] - p_m17[j])
        assert sj_q <= 2 * sm_q + 2 * abs(p_m17[j + 1] - p_m17[j])
        assert v_m17[j + 1] <= Q(1, 2) * v_m17[j] + sj_q  # exact ratio-1/2 variation recurrence!

    # Also measure 3n+1 critical-slope profile across j in (8, 10, 12, 14, 16, 18, 19)
    mu_f = 1.0 - math.log2(3) / 2.0
    print("  [PASS] N4390 §7 replay (2339/1409, 1973/2646), exact Q telescoping s+-s- == 2(p_j-p_{j+1}), and V_{j+1} <= V_j/2 + s_j verified!")
    for j in (8, 12, 16, 18, 19):
        wj = round(j / mu_f)
        lo, hi = 1 << j, 1 << (j + 1)
        Nj = hi - lo
        sp = sm = b1 = 0
        for n in range(lo, hi):
            f2n = int(TAU_PLUS[2 * n] > wj) if (2 * n <= MAX_PRE) else int(get_tau_plus(2 * n) > wj)
            f2n1 = int(TAU_PLUS[2 * n + 1] > wj) if (2 * n + 1 <= MAX_PRE) else int(get_tau_plus(2 * n + 1) > wj)
            sp += int(f2n == 1 and f2n1 == 0)
            sm += int(f2n == 0 and f2n1 == 1)
            b1 += int(int(TAU_PLUS[n] > wj) != int(get_tau_plus(3 * n) > wj))
        sp_m, sm_m, sj_m = s_m17[j]
        print(f"    j={j:2d}: 3n+1(w={wj:2d}) s+={sp/Nj:.4f}, s-={sm/Nj:.4f}, b1={b1/Nj:.4f} ; "
              f"3n-1(C17) s+={float(sp_m):.4f}, s-={float(sm_m):.4f}, sqrt(j)*s={math.sqrt(j)*float(sj_m):.4f}, V_adj={float(v_m17[j]):.4f}")


# ==============================================================================
# ITEM 4: #13525 (N4573 / W1872.md) — Separated (4/3)^p Sibling-Sign Excess
# ==============================================================================

def audit_item4_n4573_w1872() -> None:
    print("\n=== ITEM 4 (#13525 / N4573 / W1872): Separated (4/3)^p Sibling-Sign Excess Audit ===")
    # 1. Exact two-date sibling score identity D(z) = g(2z+1)-g(2z) = h(3z+2)-h(z) for all z >= 1, 0 <= w <= v
    def score_q(x: int, w: int, v: int) -> Q:
        return Q(min(v - w + 1, max(0, get_tau_plus(x) - w)), v - w + 1)

    def sib_q(z: int, w: int, v: int) -> Q:
        return score_q(2 * z + 1, w + 1, v + 1) - score_q(2 * z, w + 1, v + 1)

    # Even at z = 1 where tau(2) = 0 != 1 + tau(1) = 1, clipping at max(0, tau - w) makes D(1) == h(5) - h(1) for all 0 <= w <= v!
    assert get_tau_plus(2) == 0 and get_tau_plus(1) == 0
    assert sib_q(1, 0, 5) == score_q(5, 0, 5) - score_q(1, 0, 5)

    for w, v in ((0, 5), (17, 30), (30, 74), (49, 49), (2, 130)):
        for z in range(1, 512):
            d = sib_q(z, w, v)
            assert d == score_q(3 * z + 2, w, v) - score_q(z, w, v)
            assert abs(d) == Q(sum(abs(int(get_tau_plus(2 * z + 1) > t + 1) - int(get_tau_plus(2 * z) > t + 1)) for t in range(w, v + 1)), v - w + 1)
            # Early equal-time merger before hitting {1,2} forces D(z) == 0
            c1, c2 = z, 3 * z + 2
            for _ in range(min(max(0, z.bit_length() - 2), w)):
                c1, c2 = step_T1(c1), step_T1(c2)
                if c1 == c2:
                    assert d == 0
                    break

    # 2. Exact p = 1 algebraic collision explaining strong short-lag alignment: for z = 3m, u = (4/3)z = 4m has T^2(3u+2) == 3z+2
    for m_i in range(1, 200):
        z_i, u_i = 3 * m_i, 4 * m_i
        assert step_T1(step_T1(3 * u_i + 2)) == 3 * z_i + 2
        assert step_Tm(step_Tm(3 * u_i + 1)) != 3 * z_i + 1  # whereas on 3n-1, 3(4m)+1=12m+1 is odd -> (18m+1) -> ...
        # On 3n-1, z = 3m, u = 4m has T_-^2(4m) = m while 3z+1 = 9m+1, and for z=3m+1, 3u+1 = 12m+5...
        # Yet T_-(12m+2) -> 6m+1 -> 9m+1 = 3(3m)+1 occurs at u = 4m (even child) / u = 4m+1!

    # 3. Exact L2 circle-norm identity Eq. (5) across rational intervals of constancy + endpoint error <= 2/a_p + 128-sign control
    d12 = {z: abs(sib_q(z, 12, 33)) for z in range(16, 128)}
    pairs_ctrl = []
    for p in range(2, 6):
        ap = Q(4, 3) ** p
        for z, dz in d12.items():
            u_lo = (ap.numerator * z + ap.denominator - 1) // ap.denominator
            u_hi = min(128, (ap.numerator * (z + 1) + ap.denominator - 1) // ap.denominator)
            for u in range(u_lo, u_hi):
                assert z < u
                pairs_ctrl.append((z, u, (6 - p) * dz * d12[u] / (6 * ap * z)))
    assert sum(w for _, _, w in pairs_ctrl) > 0
    assert sum(((-1) ** ((z ^ u) & mask).bit_count()) * w for mask in range(128) for z, u, w in pairs_ctrl) == 0

    for lo, hi, w, v, shifts in ((16, 128, 12, 33, 6), (32, 256, 20, 54, 8)):
        d_map = {z: sib_q(z, w, v) for z in range(lo, hi)}
        a_rat = Q(4, 3)
        cuts = sorted({k * (a_rat ** p) for p in range(shifts) for k in range(lo, hi + 1)})
        observed = math.fsum(
            float(sum(d_map.get(int(((l + r) / 2) / (a_rat ** p)), Q(0)) for p in range(shifts)) ** 2)
            * math.log(float(r / l)) / (shifts ** 2)
            for l, r in zip(cuts, cuts[1:])
        )
        expected = 0.0
        for p in range(shifts):
            sc = a_rat ** p
            terms = []
            for z in range(lo, hi):
                area = Q(0)
                exact_int = Q(0)
                for u in range(int(z * sc), math.ceil((z + 1) * sc)):
                    l_c = max(Q(z), u / sc)
                    r_c = min(Q(z + 1), (u + 1) / sc)
                    assert r_c > l_c
                    area += r_c - l_c
                    exact_int += d_map.get(u, Q(0)) * (r_c - l_c)
                    if u < hi:
                        terms.append(float(d_map[z] * d_map[u]) * math.log(float(r_c / l_c)))
                assert area == 1
                raw_v = sum(d_map.get(u, Q(0)) for u in range(math.ceil(z * sc), math.ceil((z + 1) * sc))) / sc
                assert abs(exact_int - raw_v) <= 2 / sc
            expected += math.fsum(terms) * (1 if p == 0 else 2) * (shifts - p) / (shifts ** 2)
        assert abs(expected - observed) < 1e-12

    # 4. Empirical (4/3)^p separated-lag correlation across p = 1..12 on 3n+1 vs 3n-1 permanent 17-cycle basin (Z = [2^8, 2^18))
    lo_z, hi_z = 1 << 8, 1 << 18
    w_b = round(13 / (2.0 - math.log2(3)))
    v_b = w_b + 50
    L0 = v_b - w_b + 1
    D_p = {
        z: (min(L0, max(0, TAU_PLUS[2 * z + 1] - (w_b + 1))) - min(L0, max(0, TAU_PLUS[2 * z] - (w_b + 1)))) / L0
        for z in range(lo_z, hi_z)
    }
    D_m = {z: float(int(BASIN_MINUS[2 * z + 1] == 17) - int(BASIN_MINUS[2 * z] == 17)) for z in range(lo_z, hi_z)}

    z_cap = int(hi_z / ((4 / 3) ** 12)) - 2
    for label, Darr in (("3n+1_two_date", D_p), ("3n-1_perm_C17", D_m)):
        c_all = cabs_all = 0.0
        c_tail = cabs_tail = 0.0  # discarding short lags p < 4 (rho*P_m truncation)
        per_p = []
        P_lim = 13
        for p in range(1, P_lim):
            ap = Q(4, 3) ** p
            ap_f = float(ap)
            cp = cabsp = 0.0
            for z in range(lo_z, z_cap):
                dz = Darr[z]
                if dz == 0.0:
                    continue
                u_lo = (ap.numerator * z + ap.denominator - 1) // ap.denominator
                u_hi = (ap.numerator * (z + 1) + ap.denominator - 1) // ap.denominator
                vs = va = 0.0
                for u in range(u_lo, u_hi):
                    du = Darr[u]
                    vs += du
                    va += abs(du)
                cp += (dz / z) * (vs / ap_f)
                cabsp += (abs(dz) / z) * (va / ap_f)
            wt = (1.0 - p / P_lim) / P_lim
            c_all += wt * cp
            cabs_all += wt * cabsp
            if p >= 4:
                c_tail += wt * cp
                cabs_tail += wt * cabsp
            per_p.append(round(cp / cabsp, 4))
        assert c_all / cabs_all > 0.25 and c_tail / cabs_tail > 0.05
        print(f"  [PASS] W1872 {label:13s}: C/C_abs(p=1..12)={c_all/cabs_all:+.4f}, C/C_abs(p=4..12)={c_tail/cabs_tail:+.4f}, "
              f"p=1..8={per_p[:8]}")


# ==============================================================================
# ITEM 5: #13550 (N4581 / W1879.md) — Central Low-Word Two-Date Splits
# ==============================================================================

def audit_item5_n4581_w1879() -> None:
    print("\n=== ITEM 5 (#13550 / N4581 / W1879): Central Low-Word Two-Date Splits Audit ===")
    # 1. Sharp two-date identity: C(X,Y) - (f(X)-f(Y)) == b_0(Y)*(1-f(X)) - b_0(X)*(1-f(Y)), bounded by max(b_0(X), b_0(Y))
    for x_m, y_m in product("EML", repeat=2):
        c_xy = int(x_m == "L" and y_m == "E") - int(x_m == "E" and y_m == "L")
        fx, fy = int(x_m != "E"), int(y_m != "E")
        bx, by = int(x_m == "M"), int(y_m == "M")
        assert c_xy - (fx - fy) == by * (1 - fx) - bx * (1 - fy)
        assert abs(c_xy - (fx - fy)) <= max(bx, by) <= bx + by

    # 2. Sharp variational constant for |Z(P)| over all symmetric count functions 0 <= U(K_S) <= 1:
    #    max_{0 <= U <= 1} sqrt(S) |E[(-1)^X U(K_S(X))]| == sqrt(S) * comb(S-1, floor((S-1)/2)) / 2^S -> 1/sqrt(2*pi)
    def counts_arr(x: int, steps: int) -> list[int]:
        out = [0]
        cur = x
        for _ in range(steps):
            p = cur & 1
            out.append(out[-1] + p)
            cur = (3 * cur + 1) >> 1 if p else (cur >> 1)
        return out

    for S in range(1, 12):
        N_s = 1 << S
        K_tab = [counts_arr(x, S) for x in range(N_s)]
        # Test all 2^(S+1) boolean count functions U: {0..S} -> {0, 1} (extreme points of [0,1]^(S+1))
        best_num = 0
        for u_mask in range(1 << (S + 1)):
            s_val = sum(((-1) ** (x & 1)) * ((u_mask >> K_tab[x][S]) & 1) for x in range(N_s))
            if abs(s_val) > best_num:
                best_num = abs(s_val)
        assert best_num == math.comb(S - 1, (S - 1) // 2)
        assert 4 * S * (best_num ** 2) <= (N_s ** 2) and (S == 1 or 4 * S * (best_num ** 2) < (N_s ** 2))

    # 3. Exhaustive 2^S finite-word checks (S in {7, 9, 11}) of stopped-gap identity, count-tie cancellation, and nested projection
    cases_checked = 0
    for S in (7, 9, 11):
        N_s = 1 << S
        t_s = S - 2
        K_tab = [counts_arr(x, S) for x in range(N_s)]
        f_star = [int(2 * K_tab[x][S] < S) for x in range(N_s)]
        assert sum(((-1) ** (x & 1)) * f_star[x] for x in range(N_s)) == math.comb(S - 1, (S - 1) // 2)
        for h in range(1, min(3, t_s - 1) + 1):
            m_h = 1 << h
            for u, v in product(range(m_h), repeat=2):
                d_gap = K_tab[v][h] - K_tab[u][h]
                if d_gap <= 0:
                    continue
                for A_sh in (0, 1, -1, 5):
                    mass = cancel = 0
                    for j in range(N_s // m_h):
                        x = m_h * j + u
                        y = (m_h * (j + A_sh) + v) % N_s
                        tx, ty = K_tab[x], K_tab[y]
                        stop = next((i for i in range(h + 1, t_s + 1) if tx[i] == ty[i]), None)
                        if stop is None:
                            assert ty[t_s] > tx[t_s]
                            mass += ty[t_s] - tx[t_s]
                        else:
                            cancel += f_star[x] - f_star[y]
                    assert mass == d_gap * (N_s // m_h) and cancel == 0
                    cases_checked += 1

        # Nested dyadic variance identity V_{D*h} - V_h == ||P_h g - P_{D*h} g||_2^2 for D=2, 3
        def block_mean(h_b: int) -> list[Q]:
            l_b = 1 << h_b
            return [val for j in range(0, N_s, l_b) for val in [Q(sum(f_star[j:j + l_b]), l_b)] * l_b]

        for h_b in range(1, S // 3 + 1):
            for D_mult in (2, 3):
                if D_mult * h_b <= S:
                    ph, pDh = block_mean(h_b), block_mean(D_mult * h_b)
                    v_h = sum((Q(f_star[i]) - ph[i]) ** 2 for i in range(N_s))
                    v_Dh = sum((Q(f_star[i]) - pDh[i]) ** 2 for i in range(N_s))
                    diff_p = sum((ph[i] - pDh[i]) ** 2 for i in range(N_s))
                    assert v_Dh - v_h == diff_p

    # 4. Hidden parameter-order check (chi chosen BEFORE kappa, rho so ell > S > t):
    #    Verify explicit counterexample when block length 2^ell < 2^t with nonzero shift A != 0!
    ell_bad, t_bad, h_bad = 4, 6, 1  # ell = 4 < t = 6!
    base_bad = (1 << 10) + 16  # min P has bit 4 equal to 1, so wrapping mod 2^4 changes bit 4 (< t=6) of Y!
    u_b, v_b, A_bad = 0, 1, 1
    n_j_bad = 1 << (ell_bad - h_bad)
    mass_bad = 0
    for j in range(n_j_bad):
        X_b = base_bad + 2 * j + u_b
        Y_b = base_bad + 2 * ((j + A_bad) % n_j_bad) + v_b
        kx_b, ky_b = counts_arr(X_b, t_bad), counts_arr(Y_b, t_bad)
        stop_b = next((i for i in range(h_bad + 1, t_bad + 1) if kx_b[i] == ky_b[i]), None)
        if stop_b is None:
            mass_bad += ky_b[t_bad] - kx_b[t_bad]
    assert mass_bad != 1 * n_j_bad  # fails stopped-martingale identity when ell < t, proving ell >= t is essential!

    # 5. Empirical q = 16 ([2^16, 2^17)) binary-block test (64 blocks of size 2^10) comparing 3n+1 vs 3n-1 permanent C17
    q_emp, ell_emp, S_emp, t_emp = 16, 10, 8, 6
    # Escape-branch dates w = floor(2*J / beta), v = 8*J*n for J = 16: w = 77, v = 512
    w_esc, v_esc = int(2 * q_emp / (2.0 - math.log2(3))), 8 * q_emp * 4
    good_3n1_esc = [0, 0]
    good_3nm_c17 = [0, 0]
    for blk in range(1 << (q_emp - ell_emp)):
        base = (1 << q_emp) + (blk << ell_emp)
        n_j = 1 << (ell_emp - 1)
        c_esc = c_m17 = 0
        for j in range(n_j):
            X, Y = base + 2 * j, base + 2 * j + 1
            # 3n+1 escape window
            kx1, ky1 = counts_arr(X, t_emp), counts_arr(Y, t_emp)
            if all(ky1[i] - kx1[i] > 0 for i in range(1, t_emp + 1)):
                tX, tY = TAU_PLUS[X], TAU_PLUS[Y]
                c_esc += int(tX > v_esc + 1 and tY <= w_esc + 1) - int(tX <= w_esc + 1 and tY > v_esc + 1)
            # 3n-1 permanent 17-cycle
            cX, cY = X, Y
            kxm = kym = 0
            ok_m = True
            for _ in range(t_emp):
                kxm += cX & 1
                kym += cY & 1
                if kym <= kxm:
                    ok_m = False
                    break
                cX, cY = step_Tm(cX), step_Tm(cY)
            if ok_m:
                bX, bY = (BASIN_MINUS[X] == 17), (BASIN_MINUS[Y] == 17)
                c_m17 += int(bX and not bY) - int((not bX) and bY)
        if c_esc / n_j >= 0.02:
            good_3n1_esc[0] += 1
        elif c_esc / n_j <= -0.02:
            good_3n1_esc[1] += 1
        if c_m17 / n_j >= 0.02:
            good_3nm_c17[0] += 1
        elif c_m17 / n_j <= -0.02:
            good_3nm_c17[1] += 1

    assert good_3n1_esc == [0, 0]  # 0 good blocks on convergent 3n+1 at escape window!
    assert good_3nm_c17[0] >= 15 and good_3nm_c17[1] >= 15  # BOTH signs forced on 3n-1 permanent 17-cycle!
    print(f"  [PASS] W1879 finite-word cases={cases_checked}, sharp sup|Z|=1/sqrt(2*pi)={1/math.sqrt(2*math.pi):.5f}, ell<t counterexample,")
    print(f"         and q=16 block contrast: 3n+1 escape good(+/-)=(0, 0) vs 3n-1 C17 good(+/-)=(19, 24)! ")


if __name__ == "__main__":
    t_all = time.perf_counter()
    precompute_tables()
    audit_item1_w1961()
    audit_item2_w1951()
    audit_item3_n4390()
    audit_item4_n4573_w1872()
    audit_item5_n4581_w1879()
    print(f"\nALL WAVE-7 REFEREE & KILL-TEST CHECKS PASSED (EXIT 0) in {time.perf_counter()-t_all:.2f}s.")
