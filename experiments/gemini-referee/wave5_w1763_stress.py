#!/usr/bin/env python3
"""Adversarial Referee Audit & Boundary Transfer Stress-Test Suite (Wave-5 Track 6):
  - Part A: Line-by-line exact-arithmetic verification and kill-test replay of W1763 §§1-6
            ("Four more steps isolate the exact mass still outside 1 and 2", Solver 8 / TK457).
  - Part B: Exact mathematical and computational stress-test of Note #13223 on N4404
            (fixed block position R transfer, especially at the boundary R + h = B with
            zero free high bits, pointwise multiplicity M_R(z_0, k) vs max(1, H_R),
            L^2 collision rescue, z-box volume blowup, and W1736 clock-alignment jumping).

All mathematical assertions use exact integer and fractions.Fraction arithmetic.
Run with: python3 -I -B wave5_w1763_stress.py
"""
from __future__ import annotations

from collections import Counter, defaultdict
from fractions import Fraction
import math


def step_plus(x: int) -> int:
    """Shortcut Collatz map T(2x) = x, T(2x+1) = (3(2x+1)+1)/2 = 3x+2."""
    return (3 * x + 1) // 2 if (x & 1) else (x >> 1)


def step_minus(x: int) -> int:
    """Sign-mirror shortcut map T_-(2x) = x, T_-(2x+1) = (3(2x+1)-1)/2 = 3x+1."""
    return (3 * x - 1) // 2 if (x & 1) else (x >> 1)


def step_3nk(x: int, k_add: int) -> int:
    """Generalized shortcut map T_{3n+k}(2x) = x, T_{3n+k}(2x+1) = (3(2x+1)+k)/2."""
    return (3 * x + k_add) // 2 if (x & 1) else (x >> 1)


def scale_int(x: int, d: int) -> tuple[int, int]:
    """Scale positive integers (x, d) by powers of 3 so 1 <= x / d < 3."""
    while x < d:
        x *= 3
    while x >= 3 * d:
        d *= 3
    return x, d


def mantissa_frac(q: Fraction) -> Fraction:
    """Reduce positive rational q by powers of 3 into [1, 3)."""
    assert q > 0
    while q < 1:
        q *= 3
    while q >= 3:
        q /= 3
    return q


def gate_int(v: int, L: int, s: int) -> int:
    """Exact integer indicator 1_{m(2^s v / L) < 5/3}."""
    x, d = scale_int(v << s, L)
    return int(3 * x < 5 * d)


def gate_frac(v: int, L_q: Fraction, s_diff: int) -> int:
    """Exact rational indicator 1_{m(2^{s_diff} v / L_q) < 5/3} for s_diff >= 0."""
    q = Fraction(v << s_diff, 1) / L_q
    return int(mantissa_frac(q) < Fraction(5, 3))


def hits_to_one(x: int) -> list[int]:
    """Path from x until first arrival at 1 under step_plus."""
    out = [x]
    while x != 1:
        x = step_plus(x)
        out.append(x)
    return out


def shift_clock(L: int, s: int) -> int:
    """Exact cutoff shift delta in {2, 3, 4} from W1763 §3 Eq. (3) on m(2^{s+2}/L)."""
    a, b = scale_int(4 << s, L)
    return 2 + int(3 * a >= 4 * b) + int(a >= 2 * b)


# ==============================================================================
# PART A: Referee Audit & Exact Replay of W1763 §§1-6
# ==============================================================================

def run_part_a_w1763_audit() -> None:
    print("=== PART A: REFEREE AUDIT & EXACT REPLAY OF W1763 §§1-6 ===")

    # A1. §1 Phase intervals, {1, 2} domination, first-hit separation, and window(L)
    left_hi = Fraction(10, 9) * Fraction(3, 2)  # 5/3
    right_lo = Fraction(27, 16) * Fraction(1, 1)  # 1.6875
    right_hi = Fraction(27, 16) * Fraction(10, 9) * Fraction(3, 2)  # 45/16 = 2.8125
    assert left_hi == Fraction(5, 3)
    assert Fraction(5, 3) < right_lo < right_hi < Fraction(3, 1)
    assert mantissa_frac(Fraction(1, 16)) == Fraction(27, 16)

    # T^4 preserves 1 and 2 identically
    x1, x2 = 1, 2
    for _ in range(4):
        x1 = step_plus(x1)
        x2 = step_plus(x2)
    assert (x1, x2) == (1, 2)

    # Replay window(L) across W1763's exact test windows
    for L in (32, 257, 4096, 32768):
        starts = range(L, (10 * L + 8) // 9)
        paths = [hits_to_one(x) for x in starts]
        counts = Counter(len(a) - 1 for a in paths)
        n = len(starts)
        # First-hit separation: never tau(x2) == tau(x1) + 4
        assert not any((t + 4) in counts for t in counts)
        last = max(counts)
        for a in paths:
            a.extend([2, 1] * ((last + 8) // 2))
        P = [Counter(a[s] for a in paths) for s in range(last + 6)]
        for s in range(last + 1):
            left, right = P[s], P[s + 4]
            # Disjoint supports outside {1, 2} and domination on {1, 2}
            assert (left & right).keys() <= {1, 2}
            assert right[1] >= left[1] and right[2] >= left[2]
            variation = sum((left - right).values())
            assert variation == n - left[1] - left[2]
            assert variation == sum(c for t, c in counts.items() if t >= s + 2)
            # Test b(v) = 1_{v>2} f(v) achieves V_s identically
            b_diff = sum(
                gate_int(a[s], L, s) * (a[s] > 2)
                - gate_int(a[s + 4], L, s) * (a[s + 4] > 2)
                for a in paths
            )
            assert b_diff == variation
            # Exact one-step drop V_s - V_{s+1} == P_s(4), 100% localized at {1, 4} -> 2
            if s < last:
                var_next = sum((P[s + 1] - P[s + 5]).values())
                assert variation - var_next == left[4] == counts[s + 2]
            D = left.copy()
            D.subtract(right)
            joins = {
                u: min(abs(D[u]), abs(D[3 * u + 1]))
                for u in D
                if (u % 2 == 1) and D[u] * D[3 * u + 1] < 0
            }
            assert joins == ({1: counts[s + 2]} if counts[s + 2] else {})
    print("  [A1] W1763 §1 Eq. (1), {1,2} domination, tau!=tau'+4, and {1,4}->2 join verified.")

    # A2. §2 Repeated-segment bound H = 183,300,000,000
    F_floor = 1 << 36
    H_max = 183_300_000_000
    blk = 485
    phases: list[Fraction] = []
    u = Fraction(1, 1)
    for _ in range(blk):
        phases.append(u)
        u /= 2
        if u < 1:
            u *= 3
    score = sum(1 / x for x in phases)
    best_M = Fraction(0, 1)
    best_aj = Fraction(0, 1)
    for aj in sorted(phases):
        cand = aj * score / blk
        if cand > best_M:
            best_M = cand
            best_aj = aj
        score -= Fraction(2, 3) / aj
    assert best_aj == Fraction(1, 1)
    D_shift = 1 + Fraction(1, 10**8)
    assert (1 + Fraction(1, 3 * F_floor)) ** blk < 1 / (1 - Fraction(blk, 3 * F_floor)) < D_shift
    assert Fraction(3, 4) * best_M * D_shift < Fraction(456, 1000)
    assert Fraction(3, 4) * (blk - 1 + 1) < Fraction(365, 1)
    lower_log32 = 2 * sum(Fraction(1, (2 * i + 1) * (5 ** (2 * i + 1))) for i in range(4))
    lhs_budget = (Fraction(456, 1000) * H_max + 365) / (3 * F_floor)
    assert lhs_budget < lower_log32 < Fraction(math.log(1.5))

    # Direct check of piecewise supremum M over grid and +/- 10^{-18} around breakpoints 3 / a_j
    raw_pows = [mantissa_frac(Fraction(1, 1 << i)) for i in range(blk)]
    for num in range(1000, 3000, 19):
        z_test = Fraction(num, 1000)
        avg = sum(1 / mantissa_frac(z_test * p) for p in raw_pows) / blk
        assert avg <= best_M
    for aj in sorted(phases)[::17]:
        for eps in (Fraction(-1, 10**18), Fraction(0, 1), Fraction(1, 10**18)):
            z_test = Fraction(3, 1) / aj + eps
            avg = sum(1 / mantissa_frac(z_test * p) for p in raw_pows) / blk
            assert avg <= best_M
    print(
        f"  [A2] W1763 §2 repeated-segment horizon H={H_max:,} verified "
        f"(M={float(best_M):.12f}, 3/4*D*M={float(Fraction(3,4)*D_shift*best_M):.12f} < 0.456)."
    )

    # A3. §3 Exact clock table Eq. (3) (436,118 checks) & 11-bin rational tag Eq. (4)
    cases = 0
    for x in range(1, 4097):
        a = hits_to_one(x)
        t_hit = len(a) - 1
        a.extend([2, 1] * 3)
        for L in (x, (9 * x) // 10 + 1):
            for s in range(t_hit + 3):
                val = gate_int(a[s], L, s) - gate_int(a[s + 4], L, s)
                assert val == int(t_hit >= s + shift_clock(L, s))
                b_val = (
                    gate_int(a[s], L, s) * (a[s] > 2)
                    - gate_int(a[s + 4], L, s) * (a[s + 4] > 2)
                )
                assert b_val == int(t_hit >= s + 2)
                cases += 1
    assert cases == 436_118

    # Verify 11 bins cover [1, 3): (10/9)^11 > 3
    assert (Fraction(10, 9) ** 10) < Fraction(3, 1) < (Fraction(10, 9) ** 11)
    for r_date, s_date in ((4, 18), (10, 35)):
        n_box = 4096
        lhs_tv = 0
        out_mass = 0
        for J in range(11):
            L_J = Fraction(10, 9) ** J
            L_J_next = L_J * Fraction(10, 9)
            cnt_s: Counter[int] = Counter()
            cnt_s4: Counter[int] = Counter()
            for x in range(1, n_box + 1):
                v = x
                for _ in range(r_date):
                    v = step_plus(v)
                m_vr = mantissa_frac(Fraction(v, 1))
                if L_J <= m_vr < L_J_next:
                    vs = v
                    for _ in range(s_date - r_date):
                        vs = step_plus(vs)
                    vs4 = vs
                    for _ in range(4):
                        vs4 = step_plus(vs4)
                    cnt_s[vs] += 1
                    cnt_s4[vs4] += 1
                    if vs > 2:
                        out_mass += 1
                    if vs > 2 and vs4 > 2:
                        assert gate_frac(vs, L_J, s_date - r_date) == 1
                        assert gate_frac(vs4, L_J, s_date - r_date) == 0
            assert (cnt_s & cnt_s4).keys() <= {1, 2}
            lhs_tv += sum((cnt_s - cnt_s4).values())
        assert lhs_tv == out_mass
    print(f"  [A3] W1763 §3 Eq. (3) ({cases:,} checks) & 11-bin rational tag Eq. (4) verified.")

    # A4. §4 Variable-lag Eq. (5) & multi-cycle sandwich Eq. (6) on 3n + 5
    for d_lag in (4, 12, 24, 60, 120, 360, 840, 2520):
        m_d = mantissa_frac(Fraction(1, 1 << d_lag))
        if Fraction(5, 3) <= m_d <= Fraction(9, 5):
            assert Fraction(5, 3) <= m_d * Fraction(10, 9) * Fraction(3, 2) <= Fraction(3, 1)

    # Multi-cycle kill-test of Eq. (6) on 3n + 5 (cycles of periods 2, 3, 5, 27)
    L_mc = 900
    starts_mc = list(range(L_mc, (10 * L_mc + 8) // 9))
    sigmas: dict[int, int] = {}
    trajs: dict[int, tuple[list[int], list[int]]] = {}
    periods_seen: set[int] = set()
    for x in starts_mc:
        seq = [x]
        seen = {x: 0}
        cur = x
        while True:
            cur = step_3nk(cur, 5)
            if cur in seen:
                idx = seen[cur]
                # W1763 §4 line 139: sigma is the FIRST DATE WITH A REPEATED VALUE (len(seq) = idx + period)
                sigmas[x] = len(seq)
                periods_seen.add(len(seq) - idx)
                trajs[x] = (seq[:idx], seq[idx:])
                break
            seen[cur] = len(seq)
            seq.append(cur)
    assert {3, 5, 27}.issubset(periods_seen)
    for s_mc in (4, 6, 7):
        lcm_req = 1
        for i in range(1, max(2, s_mc) + 1):
            lcm_req = math.lcm(lcm_req, i)
        step_m = mantissa_frac(Fraction(1, 1 << lcm_req))
        cur_m = Fraction(1, 1)
        d_mc = 0
        for mult in range(1, 200):
            cur_m = mantissa_frac(cur_m * step_m)
            if Fraction(5, 3) <= cur_m <= Fraction(9, 5):
                d_mc = mult * lcm_req
                break
        assert d_mc > 0

        def state_at(x_key: int, t_step: int) -> int:
            pre, cyc = trajs[x_key]
            return pre[t_step] if t_step < len(pre) else cyc[(t_step - len(pre)) % len(cyc)]

        ps = Counter(state_at(x, s_mc) for x in starts_mc)
        psd = Counter(state_at(x, s_mc + d_mc) for x in starts_mc)
        tv_num = sum((ps - psd).values())
        lo_num = sum(1 for x in starts_mc if sigmas[x] > s_mc + d_mc)
        hi_num = sum(1 for x in starts_mc if sigmas[x] > s_mc)
        assert lo_num <= tv_num <= hi_num
    print("  [A4] W1763 §4 Eq. (5) & multi-cycle Eq. (6) verified on 3n+5 (periods 3, 5, 27).")


# ==============================================================================
# PART B: Stress-Test of Note #13223 Fixed-Block R & Boundary R + h = B Transfer
# ==============================================================================

def forward_R_plus(x: int, R: int) -> tuple[int, int]:
    """Return (T_+^R(x), K_R^+(x))."""
    k = 0
    for _ in range(R):
        if x & 1:
            x = (3 * x + 1) >> 1
            k += 1
        else:
            x >>= 1
    return x, k


def forward_R_minus(x: int, R: int) -> tuple[int, int]:
    """Return (T_-^R(x), K_R^-(x))."""
    k = 0
    for _ in range(R):
        if x & 1:
            x = (3 * x - 1) >> 1
            k += 1
        else:
            x >>= 1
    return x, k


def step_two_minimax(V: list[int], m_pow: int) -> list[int]:
    """Exact 2-even-step (Delta e = 2, Delta k_0 <= 2) adversarial-minimum operator
    on Z / 3^{m_pow} Z for the 3n-1 backward tree of 1, summing over the uniquely
    decodable prefix-E macro-alphabet S = {EE, EEO, EEOO, EOE, EOEO, EOOE}.
    """
    assert m_pow >= 2
    M3 = 3 ** m_pow
    M3_1 = 3 ** (m_pow - 1)
    V1 = [0] * M3
    V2 = [0] * M3
    for c in range(M3):
        c2 = (2 * c) % M3
        v1 = V[c2]
        v2 = V[c2]
        if c2 % 3 == 1:
            b1 = ((2 * c2 + 1) // 3) % M3_1
            v1 += min(V[b1 + d1 * M3_1] for d1 in range(3))
            best2 = None
            for d1 in range(3):
                ch1 = b1 + d1 * M3_1
                sub2 = V[ch1]
                if ch1 % 3 == 1:
                    b2 = ((2 * ch1 + 1) // 3) % M3_1
                    sub2 += min(V[b2 + d2 * M3_1] for d2 in range(3))
                if best2 is None or sub2 < best2:
                    best2 = sub2
            assert best2 is not None
            v2 += best2
        V1[c] = v1
        V2[c] = v2

    Vt = [0] * M3
    for c in range(M3):
        c2 = (2 * c) % M3
        tot = V2[c2]
        if c2 % 3 == 1:
            b1 = ((2 * c2 + 1) // 3) % M3_1
            best_eo = None
            for d1 in range(3):
                ch1 = b1 + d1 * M3_1
                sub = V1[ch1]
                if ch1 % 3 == 1:
                    b2 = ((2 * ch1 + 1) // 3) % M3_1
                    sub += min(V[(2 * (b2 + d2 * M3_1)) % M3] for d2 in range(3))
                if best_eo is None or sub < best_eo:
                    best_eo = sub
            assert best_eo is not None
            tot += best_eo
        Vt[c] = tot
    return Vt


def exact_spine_multiplicity(R: int, k: int, balanced_C: float | None = None) -> int:
    """Exact count M_R(3^k - 1, k) = #{0 <= r < 2^R : K_R(r) = k, T^R(r) = 3^k - 1}
    via exact backward tree from z_0 = 3^k - 1. If balanced_C is provided (for R = 2k),
    restricts to paths satisfying max_{0 <= j <= R} |K_j(r) - j/2| <= balanced_C * sqrt(R).
    """
    z0 = (3 ** k) - 1
    thresh = (balanced_C * math.sqrt(R)) if balanced_C is not None else None
    cur = [(z0, 0)]
    for s_back in range(1, R + 1):
        rem_after = R - s_back
        nxt: list[tuple[int, int]] = []
        for y, ku in cur:
            # Even backward step y -> 2y (ku unchanged)
            if ku + rem_after >= k:
                if thresh is None or abs(0.5 * s_back - ku) <= thresh:
                    nxt.append((y << 1, ku))
            # Odd backward step y -> (2y - 1)/3 when y == 2 (mod 3)
            if ku + 1 <= k and (y % 3 == 2):
                if thresh is None or abs(0.5 * s_back - (ku + 1)) <= thresh:
                    nxt.append(((2 * y - 1) // 3, ku + 1))
        cur = nxt
    return len(cur)


def aligned_offset_w1736(x: int, t: int) -> int:
    """Unique r in {0, ..., 7} such that m(x * 2^{-(t+r)}) in [1, 32/27) (W1736 §1)."""
    for r in range(8):
        a, b = scale_int(x, 1 << (t + r))
        if 27 * a < 32 * b:
            return r
    raise RuntimeError("No W1736 alignment offset found")


def run_part_b_13223_stress() -> None:
    print("\n=== PART B: STRESS-TEST OF NOTE #13223 FIXED-BLOCK R & R + h = B TRANSFER ===")

    # B1. Base-3^k quotient-remainder theorem 0 <= T^R(r) <= 3^k - 1 & forced-parity z-box bijection
    for R in (8, 11, 13):
        for r in range(1 << R):
            z0, k = forward_R_plus(r, R)
            assert 0 <= z0 <= (3 ** k) - 1
        # Verify supremum 3^k - 1 is attained at r = 2^R - 2^{R-k} for all 0 <= k <= R
        for k in range(R + 1):
            r_ext = (1 << R) - (1 << (R - k))
            z_ext, k_ext = forward_R_plus(r_ext, R)
            assert (z_ext, k_ext) == ((3 ** k) - 1, k)

    # Verify exact bijection (z_0, omega) <-> z in [0, 3^k 2^h) at R = 7, h = 5, B = 12
    R_bij, h_bij = 7, 5
    mod_2h = 1 << h_bij
    parity_rep: dict[tuple[int, ...], int] = {}
    for u in range(mod_2h):
        cur = u
        pw = []
        for _ in range(h_bij):
            pw.append(cur & 1)
            cur = step_plus(cur)
        parity_rep[tuple(pw)] = u
    assert len(parity_rep) == mod_2h

    for k_bij in (0, 3, 4, 6):
        pow3k = 3 ** k_bij
        inv3k = pow(pow3k, -1, mod_2h)
        for omega, u_omega in list(parity_rep.items())[::5]:
            slice_set = set()
            for z0 in range(pow3k):
                w = ((u_omega - z0) * inv3k) % mod_2h
                z_val = z0 + pow3k * w
                assert 0 <= z_val < pow3k * mod_2h
                assert (z_val % pow3k, z_val // pow3k) == (z0, w)
                assert z_val % mod_2h == u_omega
                slice_set.add(z_val)
            assert len(slice_set) == pow3k
    print("  [B1] Base-3^k bound 0 <= T^R(r) <= 3^k-1 & forced-parity z-box bijection verified.")

    # B2. Exact 3n+1 <-> 3n-1 Complement Duality: T_+^R(2^R - n) == 3^k - 1 <=> T_-^R(n) == 1
    for R in (8, 12, 14):
        two_R = 1 << R
        for n in range(1, two_R):
            r = two_R - n
            z_p, k_p = forward_R_plus(r, R)
            z_m, k_m = forward_R_minus(n, R)
            assert k_p == k_m
            assert z_p + z_m == (3 ** k_p)
            assert (z_p == (3 ** k_p) - 1) == (z_m == 1)
    print("  [B2] Exact Complement Duality T_+^R(2^R - n) = 3^k - 1 <=> T_-^R(n) = 1 verified.")

    # B3. Unconditional Mod-27 and Mod-243 Collatz-Wielandt Minimax Certificates
    certs: dict[int, Fraction] = {}
    for m_pow in (3, 5):
        M3 = 3 ** m_pow
        W_vec = [0 if (c % 3 == 0) else 1 for c in range(M3)]
        for _ in range(30):
            W_vec = step_two_minimax(W_vec, m_pow)
        W_next = step_two_minimax(W_vec, m_pow)
        # Check W_vec[2] > 0 (odd k=R/2 root y0=2), W_vec[4] > 0 (even k=R/2 root y0=4),
        # and componentwise T_two(W_vec)[c] >= gamma2 * W_vec[c] for ALL c in 0..3^m - 1
        assert W_vec[2] > 0 and W_vec[4] > 0
        gamma2 = min(Fraction(W_next[c], W_vec[c]) for c in range(M3) if W_vec[c] > 0)
        for c in range(M3):
            assert Fraction(W_next[c], 1) >= gamma2 * Fraction(W_vec[c], 1)
        assert gamma2 > Fraction(16, 9)
        certs[m_pow] = gamma2

    assert certs[3] > Fraction(183, 100) > Fraction(16, 9)
    assert certs[5] > Fraction(192, 100) > Fraction(16, 9)

    # Soundness check: T_two^n([1]*27)[2] <= exact M_{4n+2}(3^{2n+1}-1, 2n+1) for n = 1..9
    W_ones = [1] * 27
    for n_iter in range(1, 10):
        W_ones = step_two_minimax(W_ones, 3)
        k_odd = 2 * n_iter + 1
        R_odd = 2 * k_odd
        M_true = exact_spine_multiplicity(R_odd, k_odd)
        assert W_ones[2] <= M_true

    # Exact central-k (k = R/2), balanced-walk central-k, and critical-k (H_R < 1) evaluations
    M_60_30 = exact_spine_multiplicity(60, 30)
    H_60_30 = Fraction(1 << 60, 3 ** 30)
    assert M_60_30 == 96_266
    assert Fraction(M_60_30, 1) > Fraction(17, 1) * H_60_30

    M_bal_52 = exact_spine_multiplicity(52, 26, balanced_C=1.5)
    H_52_26 = Fraction(1 << 52, 3 ** 26)
    assert M_bal_52 == 18_395
    assert Fraction(M_bal_52, 1) > Fraction(10, 1) * H_52_26

    M_80_51 = exact_spine_multiplicity(80, 51)
    H_80_51 = Fraction(1 << 80, 3 ** 51)
    assert H_80_51 < 1  # max(1, H_R) == 1
    assert M_80_51 == 64_217
    print(
        f"  [B3] Unconditional exponential blowup certified: "
        f"mod-27 gamma2={float(certs[3]):.6f} > 16/9, mod-243 gamma2={float(certs[5]):.6f} > 16/9; "
        f"M_60(3^30-1,30)={M_60_30:,} ({float(M_60_30/H_60_30):.2f}*H_R), "
        f"M_bal_52={M_bal_52:,} ({float(M_bal_52/H_52_26):.2f}*H_R), "
        f"M_80(3^51-1,51)={M_80_51:,} (H_80={float(H_80_51):.4f}<1)."
    )

    # B4. L^2 second-moment collision stability vs L^infty spike (constructive rescue)
    l2_ratios: list[float] = []
    linf_ratios: list[float] = []
    for R in (8, 12, 16, 18):
        k_half = R // 2
        counts_z0: Counter[int] = Counter()
        for r in range(1 << R):
            z0, k = forward_R_plus(r, R)
            if k == k_half:
                counts_z0[z0] += 1
        comb_Rk = math.comb(R, k_half)
        assert sum(counts_z0.values()) == comb_Rk
        H_R = Fraction(1 << R, 3 ** k_half)
        l2_sum = sum(m * m for m in counts_z0.values())
        l2_vs_HR = Fraction(l2_sum, comb_Rk) / H_R
        linf_vs_HR = Fraction(max(counts_z0.values()), 1) / H_R
        assert l2_vs_HR < 1  # Mean collision multiplicity is strictly below H_R!
        l2_ratios.append(float(l2_vs_HR))
        linf_ratios.append(float(linf_vs_HR))
    assert l2_ratios[-1] < l2_ratios[0] and linf_ratios[-1] > linf_ratios[0]
    print(
        f"  [B4] L^2 collision rescue verified across R=8..18 (k=R/2): "
        f"(sum M^2)/(C(R,k)*H_R) decreases {l2_ratios[0]:.3f}->{l2_ratios[-1]:.3f} < 1 "
        f"while max M / H_R grows {linf_ratios[0]:.3f}->{linf_ratios[-1]:.3f}."
    )

    # B5. Boundary R + h = B (zero free high bits) obstructions:
    #     (i) Large-k z-box volume blowup 3^k 2^h >> 2^B
    R_vol, h_vol = 40, 10
    B_vol = R_vol + h_vol
    assert (3 ** 26) * (1 << h_vol) > (1 << B_vol)  # Already exceeds 2^B at k = 26
    assert Fraction((3 ** R_vol) * (1 << h_vol), 1 << B_vol) == Fraction(3, 2) ** R_vol

    #     (ii) W1736 8-offset clock jumping inside a single fixed-(k, omega) z-box at R + h = B
    B_clk, R_clk, h_clk = 16, 10, 6
    t_clk = 5 * B_clk
    k_clk = 5
    pow3k_clk = 3 ** k_clk
    mod2h_clk = 1 << h_clk
    inv3k_clk = pow(pow3k_clk, -1, mod2h_clk)
    z0_map: dict[int, list[int]] = defaultdict(list)
    for r in range(1 << R_clk):
        z0, k = forward_R_plus(r, R_clk)
        if k == k_clk:
            z0_map[z0].append(r)
    offsets_in_zbox = set()
    for z0, r_list in z0_map.items():
        w = ((0 - z0) * inv3k_clk) % mod2h_clk  # Forced parity word u(omega) == 0 mod 2^h
        for r in r_list:
            x_val = r + (w << R_clk)
            if 1 <= x_val <= (1 << B_clk):
                offsets_in_zbox.add(aligned_offset_w1736(x_val, t_clk))
    assert offsets_in_zbox == set(range(8))

    #     (iii) One-bit flip clock-mismatch rates s(x) != s(x ^ 2^{B-1-d}) near top of w
    B_flp = 14
    t_flp = 5 * B_flp
    N_flp = 1 << B_flp
    offs = [0] + [aligned_offset_w1736(x, t_flp) for x in range(1, N_flp)]
    top_mismatch_rates: list[Fraction] = []
    for d in range(3):
        bit = 1 << (B_flp - 1 - d)
        mismatches = sum(
            1 for x in range(1, N_flp)
            if 1 <= (x ^ bit) < N_flp and offs[x] != offs[x ^ bit]
        )
        total_pairs = sum(1 for x in range(1, N_flp) if 1 <= (x ^ bit) < N_flp)
        rate = Fraction(mismatches, total_pairs)
        assert rate > Fraction(4, 5)  # > 80% clock mismatch on all top 3 bits!
        top_mismatch_rates.append(rate)

    #     (iv) Top-octave pinning x in [2^{B-1}, 2^B) loses 50% of forced-parity z_0 lifts
    missing_top_octave = 0
    for z0 in range(pow3k_clk):
        w = ((0 - z0) * inv3k_clk) % mod2h_clk
        if w < (1 << (h_clk - 1)):
            missing_top_octave += 1
    assert Fraction(1, 3) < Fraction(missing_top_octave, pow3k_clk) < Fraction(2, 3)

    print(
        f"  [B5] R+h=B zero-free-high-bits obstructions verified: "
        f"all 8 W1736 clock offsets hit in one z-box; top-3 bit-flip clock-jump rates "
        f"= {[round(100*float(r), 2) for r in top_mismatch_rates]}%; "
        f"top-octave pinning drops {missing_top_octave}/{pow3k_clk} ({100*missing_top_octave/pow3k_clk:.1f}%) z_0 lifts."
    )


if __name__ == "__main__":
    run_part_a_w1763_audit()
    run_part_b_13223_stress()
    print("\nALL WAVE-5 W1763 REFEREE AUDITS & #13223 BOUNDARY STRESS-TESTS PASSED (EXIT 0).")
