#!/usr/bin/env python3
"""Wave-6 Track 7 Exact-Arithmetic Verification & Prototype Suite:
  Task A: Independent Exact Replay, Uniform Certification & Brute-Force DP Audit of #13191 (8 Ordered Slots on N4403)
  Task B: Multi-Step Backward Predecessor-Tree Pruning Prototype & Barrier Theorem Verification for Claim C08 (Row A)

Run with:
  python3 -I -B wave6_eight_slot_and_c08.py
All mathematical claims are certified using exact int and fractions.Fraction arithmetic (zero floating-point trust).
"""
from fractions import Fraction as Q
from functools import lru_cache
import time

# ==============================================================================
# PART 1: TASK A — #13191 EIGHT-SLOT ORDERED AUTOMATON & UNIFORM CERTIFICATION
# ==============================================================================

def v3(n: int) -> int:
    c = 0
    while n % 3 == 0:
        c += 1
        n //= 3
    return c


def build_Um_tree(t: int, max_f: int):
    """Exact backward enumeration of all U_{3^t} residuals b in [3^t, 2^f * 3^t] reaching 3^t in f even steps."""
    m = 3 ** t
    by_f = [[] for _ in range(max_f + 1)]
    by_f[0].append((m, 0))
    if max_f == 0:
        return by_f
    queue = [(2 * m, 1, 0)]
    while queue:
        x, ev, od = queue.pop()
        by_f[ev].append((x, od))
        if ev < max_f:
            queue.append((x << 1, ev + 1, od))
        num = (x << 1) + m
        if num % 3 == 0:
            b = num // 3
            if (b & 1) == 1 and b > m:
                queue.append((b, ev, od + 1))
    return by_f


def build_policy_charges(scale: int = 1 << 60, max_f: int = 18):
    """Exact W1735 §4 fixed one-count rival policy charges C_f(ell) for ell in {2, 5, 8}."""
    by_f_3 = build_Um_tree(1, 12)
    c_exact = {}
    c_scaled = {}
    for ell in (2, 5, 8):
        arr_q = []
        arr_s = []
        for f in range(max_f + 1):
            if f <= 12:
                s = Q(0)
                for b, _ in by_f_3[f]:
                    if ((ell << f) - b) % 9 == 6:
                        s += max(Q(3, 2 << f), Q(9, (8 << f) - b)) ** 2
                arr_q.append(s)
            else:
                arr_q.append(Q((1 << f) // 3 + 1, 1) * Q(81, 25) * Q(1, 1 << (2 * f)))
            arr_s.append((arr_q[-1].numerator * scale + arr_q[-1].denominator - 1) // arr_q[-1].denominator)
        # Verify W1735 total budget < 0.048 for each ell in {2, 5, 8}:
        tail_13 = Q(81, 25) * (Q(1, 3 * (1 << 12)) + Q(4, 3 * (1 << 26)))
        assert sum(arr_q[:13]) + tail_13 < Q(48, 1000)
        c_exact[ell] = arr_q
        c_scaled[ell] = arr_s
    return c_exact, c_scaled


def get_A_k_finite(y: int, k: int, max_f: int):
    """Enumerate all positive integers u reaching odd y in k odd steps and k + f even steps (0 <= f <= max_f)."""
    odd_roots_by_f = [[] for _ in range(max_f + 1)]

    def dfs(cur: int, odds_left: int, f_used: int):
        if odds_left == 0:
            odd_roots_by_f[f_used].append(cur)
            return
        rem = cur % 3
        if rem == 0:
            return
        q_start = 2 if rem == 1 else 1
        max_q = 1 + (max_f - f_used)
        for q in range(q_start, max_q + 1, 2):
            prev = ((cur << q) - 1) // 3
            if prev >= 1:
                dfs(prev, odds_left - 1, f_used + (q - 1))

    dfs(y, k, 0)
    starts = []
    for f_odd, roots in enumerate(odd_roots_by_f):
        for u_odd in roots:
            for r_init in range(max_f - f_odd + 1):
                starts.append((u_odd << r_init, f_odd + r_init))
    return starts


def make_rep_y(h: int, t: int, z_res: int, floor_val: int = 1 << 38) -> int:
    """Construct an exact odd integer y >= floor_val with v3(y + 1) = h and core z === z_res (mod 3^(t+1))."""
    mod3 = 3 ** (t + 1)
    mod2 = 1 << (h + 1)
    mod_all = mod3 * mod2
    m_step = ((-1 - z_res) * pow(mod3, -1, mod2)) % mod2
    z0 = z_res + mod3 * m_step
    approx_z = (floor_val * (1 << h)) // (3 ** h) + 10
    if z0 < approx_z:
        steps = (approx_z - z0 + mod_all - 1) // mod_all
        z0 += steps * mod_all
    s = (z0 + 1) >> h
    y = (3 ** h) * s - 1
    assert (y & 1) == 1 and y >= floor_val and v3(y + 1) == h
    assert (((y + 1) // (3 ** h)) * (1 << h) - 1) % mod3 == z_res
    return y


def check_single_mid_fast_f5(y: int, k: int, policy_s: dict, max_f_mid: int = 5, max_f_enum: int = 8):
    """Fast 60-bit fixed-point candidate filter for single odd-middle W1735 pass with excess f0 <= 5."""
    starts = get_A_k_finite(y, k, max_f_enum)
    if not starts:
        return False, 99, ()
    num = (y * y) << 60
    w_u = sum(num // (u * u) for u, _ in starts)
    odd_mids = sorted([(f, u) for u, f in starts if (u & 1) and u % 3 == 2 and f <= max_f_mid])
    if not odd_mids:
        return False, 99, ()
    trajs = {}
    all_sites = {}
    for u, _ in starts:
        cur, kc, age = u, 0, 0
        path = [(0, cur, 0)]
        all_sites.setdefault((0, cur, 0), []).append(u)
        while not (kc == k and cur == y):
            age += 1
            if cur & 1:
                kc += 1
                cur = (3 * cur + 1) >> 1
            else:
                cur >>= 1
            path.append((age, cur, kc))
            all_sites.setdefault((age, cur, kc), []).append(u)
        trajs[u] = path

    for f0, v0 in odd_mids:
        wt_v = num // (v0 * v0)
        if 1000 * wt_v <= 5 * w_u:
            continue
        ok = True
        for age, site, kc in trajs[v0]:
            tz = (site & -site).bit_length() - 1
            osite = site >> tz
            if kc == 0:
                if osite % 3 == 0:
                    ok = False
                    break
            else:
                st_a = get_A_k_finite(osite, kc, max_f_enum)
                ma = sum(num // (u * u) for u, _ in st_a if u % 3 == 2)
                da = sum(num // (u * u) for u, _ in st_a if u % 3 != 2)
                if 100 * ma <= 31 * da:
                    ok = False
                    break
            grp = all_sites[(age, site, kc)]
            mg = sum(num // (g * g) for g in grp if g % 3 == 2)
            dg = sum(num // (g * g) for g in grp if g % 3 != 2)
            c08r = 0
            if kc > 0:
                ec = age - kc

                def bdfs(cs: int, ol: int, eu: int):
                    nonlocal c08r
                    if ol == 0:
                        if (cs & 1) and (cs % 3 == 0):
                            fsh = ec - eu
                            ell = (2 * (cs + 1)) % 9
                            c08r += ((num // (cs * cs)) * policy_s[ell][fsh]) >> 60
                        if eu < ec:
                            bdfs(cs << 1, 0, eu + 1)
                        return
                    if eu < ec:
                        bdfs(cs << 1, ol, eu + 1)
                    if (2 * cs - 1) % 3 == 0:
                        pr = (2 * cs - 1) // 3
                        if pr >= 1 and (pr & 1):
                            bdfs(pr, ol - 1, eu)

                bdfs(site, kc - 1, 0)
            if 1000 * mg <= 5 * dg + 1000 * c08r:
                ok = False
                break
        if ok:
            cur = v0
            word = []
            for _ in range(k):
                nxt = 3 * cur + 1
                q = (nxt & -nxt).bit_length() - 1
                word.append(q)
                cur = nxt >> q
            return True, f0, tuple(word)
    return False, 99, ()


def build_Um_bucketed(t: int, max_f: int = 13):
    """Build O(1) residue-bucketed U_{3^t} counts by (f, b mod 3^t) and verify max_od bounds."""
    tree = build_Um_tree(t, max_f)
    m = 3 ** t
    buckets = [[0] * m for _ in range(max_f + 1)]
    max_od_f5 = 0
    max_od_f7 = 0
    for ev in range(max_f + 1):
        for b, od in tree[ev]:
            buckets[ev][b % m] += 1
            if ev <= 5 and od > max_od_f5:
                max_od_f5 = od
            if ev <= 7 and od > max_od_f7:
                max_od_f7 = od
    return buckets, max_od_f5, max_od_f7


def certify_triple_uniform_exact(
    h: int, t: int, zr: int, y_floor: int, buckets_by_t: dict, policy_q: dict, f_enum: int = 7, max_f_tbl: int = 13
) -> bool:
    """100% exact Fraction interval + infinite-f tail proof that EVERY odd integer y >= y_floor
    realizing (h, t, zr) passes W1735's fixed one-count policy test."""
    k = h + t
    y_rep = make_rep_y(h, t, zr, max(y_floor, 1 << 36))
    starts = get_A_k_finite(y_rep, k, f_enum)
    if not starts:
        return False
    pow3_k = 3 ** k
    start_templates = []
    for u_rep, fu in starts:
        bu = (y_rep << (k + fu)) - pow3_k * u_rep
        assert 0 <= bu < (pow3_k << fu)
        if (y_floor << (k + fu)) - bu < pow3_k:
            return False
        start_templates.append((u_rep, fu, bu, u_rep % 3, (u_rep & 1) == 1))

    def tail_weight(osite_rep: int, osite_min: int, kc: int) -> Q:
        hr = v3(osite_rep + 1)
        tr = kc - hr
        v_min = Q(2, 3) ** kc * Q(osite_min + 1, 1)
        assert v_min > 1
        factor = (Q(osite_min, 1) / (v_min - 1)) ** 2
        tail = factor * Q(1, 1 << max_f_tbl)
        if tr <= 0:
            b0 = buckets_by_t[0]
            for f in range(f_enum + 1, max_f_tbl + 1):
                if b0[f][0]:
                    tail += factor * Q(b0[f][0], 1 << (2 * f))
            return tail
        if tr <= 7:
            sr = (osite_rep + 1) // (3 ** hr)
            m = 3 ** tr
            zrc = ((sr << hr) - 1) % m
            l_mod = ((1 << tr) * (zrc + 1)) % m
            bt = buckets_by_t[tr]
            for f in range(f_enum + 1, max_f_tbl + 1):
                cnt = bt[f][(l_mod << f) % m]
                if cnt:
                    tail += factor * Q(cnt, 1 << (2 * f))
            return tail
        return factor * Q(1, 1 << f_enum)

    wu_upper = tail_weight(y_rep, y_floor, k) + sum(
        (Q(pow3_k, 1) / (Q(1 << (k + fu), 1) - Q(bu, y_floor))) ** 2
        for _, fu, bu, _, _ in start_templates
    )

    trajs = {}
    all_sites = {}
    for u_rep, _, _, _, _ in start_templates:
        cur, kc, age = u_rep, 0, 0
        path = [(0, cur, 0)]
        all_sites.setdefault((0, cur, 0), []).append(u_rep)
        while not (kc == k and cur == y_rep):
            age += 1
            if cur & 1:
                kc += 1
                cur = (3 * cur + 1) >> 1
            else:
                cur >>= 1
            path.append((age, cur, kc))
            all_sites.setdefault((age, cur, kc), []).append(u_rep)
        trajs[u_rep] = path

    odd_mids = sorted([(fu, u_rep) for u_rep, fu, _, u_mod3, is_odd in start_templates if is_odd and u_mod3 == 2 and fu <= 5])
    for f0, v0_rep in odd_mids:
        wv_lower = Q(pow3_k, 1 << (k + f0)) ** 2
        if 1000 * wv_lower <= 5 * wu_upper:
            continue
        ok = True
        for age, site_rep, kc in trajs[v0_rep]:
            rem_t = (k + f0) - age
            rem_odd = k - kc
            pow3_rem = 3 ** rem_odd
            c_rem = (y_rep << rem_t) - pow3_rem * site_rep
            site_min = ((y_floor << rem_t) - c_rem) // pow3_rem
            if site_min < 1:
                ok = False
                break
            tz = (site_rep & -site_rep).bit_length() - 1
            osite_rep = site_rep >> tz
            osite_min = site_min >> tz
            if kc == 0:
                if osite_rep % 3 == 0:
                    ok = False
                    break
            else:
                st_a = get_A_k_finite(osite_rep, kc, f_enum)
                pow3_kc = 3 ** kc
                ma_lower = Q(0)
                da_upper = tail_weight(osite_rep, osite_min, kc)
                for ua_rep, fa in st_a:
                    ba = (osite_rep << (kc + fa)) - pow3_kc * ua_rep
                    if (osite_min << (kc + fa)) - ba < pow3_kc:
                        ok = False
                        break
                    if ua_rep % 3 == 2:
                        ma_lower += Q(pow3_kc, 1 << (kc + fa)) ** 2
                    else:
                        da_upper += (Q(pow3_kc, 1) / (Q(1 << (kc + fa), 1) - Q(ba, osite_min))) ** 2
                if not ok or 100 * ma_lower <= 31 * da_upper:
                    ok = False
                    break

            ec = age - kc
            pow3_kc = 3 ** kc
            mg_lower = Q(0)
            dg_upper = Q(0)
            for g_rep in all_sites[(age, site_rep, kc)]:
                bg_s = (site_rep << age) - pow3_kc * g_rep
                if g_rep % 3 == 2:
                    mg_lower += Q(pow3_kc, 1 << age) ** 2
                else:
                    dg_upper += (Q(pow3_kc, 1) / (Q(1 << age, 1) - Q(bg_s, site_min))) ** 2

            c08r_upper = Q(0)
            if kc > 0:
                pow3_km1 = 3 ** (kc - 1)

                def bdfs_exact(cs_rep: int, ol: int, eu: int):
                    nonlocal c08r_upper, ok
                    if ol == 0:
                        if (cs_rep & 1) and (cs_rep % 3 == 0):
                            fsh = ec - eu
                            ell = (2 * (cs_rep + 1)) % 9
                            sh = (kc - 1) + eu
                            b_cs = (site_rep << sh) - pow3_km1 * cs_rep
                            if (site_min << sh) - b_cs < 3 * pow3_km1:
                                ok = False
                                return
                            w_cs_up = (Q(pow3_km1, 1) / (Q(1 << sh, 1) - Q(b_cs, site_min))) ** 2
                            c08r_upper += w_cs_up * policy_q[ell][fsh]
                        if eu < ec:
                            bdfs_exact(cs_rep << 1, 0, eu + 1)
                        return
                    if eu < ec:
                        bdfs_exact(cs_rep << 1, ol, eu + 1)
                    if (2 * cs_rep - 1) % 3 == 0:
                        pr = (2 * cs_rep - 1) // 3
                        if pr >= 1 and (pr & 1):
                            bdfs_exact(pr, ol - 1, eu)

                bdfs_exact(site_rep, kc - 1, 0)
            if not ok or 1000 * mg_lower <= 5 * dg_upper + 1000 * c08r_upper:
                ok = False
                break
        if ok:
            return True
    return False


def run_age_automaton_13191(D: int, H: int, K: int, pass_triples: set[tuple[int, int, int]]) -> tuple[int, bool, int, int]:
    """Exact age-b automaton of Note #13191 (J = D + H, x mod 3^(J-1), b in 0..J)."""
    J = D + H
    mod_x = 3 ** (J - 1)
    mod_y = 3 ** J
    p3 = [3 ** i for i in range(J + 2)]
    inv2 = [pow(2, -q, mod_y) for q in range(2 * D + 1)]
    s_stride = J + 1
    neg_inf = -10**9

    y_trans_lt = [None] * mod_y
    y_trans_eq = [None] * mod_y
    for y in range(mod_y):
        if y % 3 == 0:
            continue
        yx_base = (y % mod_x) * s_stride
        s = y + 1
        h = 0
        while h < J and s % 3 == 0:
            h += 1
            s //= 3
        if h >= J:
            tbl = [None] * (J + 1)
            for B in range(1, J):
                tbl[B] = ((yx_base + B, 0),)
            tbl[J] = ((yx_base + J, K * D),)
            y_trans_lt[y] = tbl
            y_trans_eq[y] = tbl
        else:
            lags_eq = tuple(range(h, h + D))
            if h <= H:
                z = (s << h) - 1
                lags_lt = tuple(
                    h + t for t in range(D)
                    if t == 0 or (h, t, z % p3[t + 1]) not in pass_triples
                )
            else:
                lags_lt = lags_eq
            for is_lt, lags in ((True, lags_lt), (False, lags_eq)):
                tbl = [None] * (J + 1)
                for B in range(1, J + 1):
                    extras = 0
                    elig = []
                    for lg in lags:
                        if lg < B:
                            elig.append(lg)
                        elif B == J:
                            extras += 1
                    opts = [(yx_base + B, K * extras)]
                    m_el = len(elig)
                    for idx in range(m_el):
                        opts.append((yx_base + elig[idx], K * ((m_el - idx) + extras)))
                    tbl[B] = tuple(opts)
                if is_lt:
                    y_trans_lt[y] = tbl
                else:
                    y_trans_eq[y] = tbl

    best = [neg_inf] * (mod_x * s_stride)
    frontier = set()
    for x in range(mod_x):
        if x % 3 == 0:
            continue
        s1 = x * s_stride + 1
        sJ = x * s_stride + J
        best[s1] = 0
        best[sJ] = -D * K
        frontier.add(s1)
        frontier.add(sJ)

    pens = [(K + 1) * (q - 1) for q in range(2 * D + 1)]
    inv2_1 = inv2[1]
    for _ in range(250):
        if not frontier:
            vals = [v for v in best if v > neg_inf]
            return len(vals), True, min(vals), max(vals)
        nxt_frontier = set()
        for st in frontier:
            cur = best[st]
            if cur > 20:
                vals = [v for v in best if v > neg_inf]
                return len(vals), False, min(vals), cur
            x, b = divmod(st, s_stride)
            B = J if (b + 1 >= J) else (b + 1)
            base3x1 = 3 * x + 1
            # q = 1 (no failure allowed, next age = B, zero penalty):
            y1 = (base3x1 * inv2_1) % mod_y
            ns1 = (y1 % mod_x) * s_stride + B
            if cur > best[ns1]:
                best[ns1] = cur
                nxt_frontier.add(ns1)
            # q = 2 .. 2D - 1:
            for q in range(2, 2 * D):
                pen = pens[q]
                y = (base3x1 * inv2[q]) % mod_y
                for ns, kgain in y_trans_lt[y][B]:
                    nv = cur + kgain - pen
                    if nv > best[ns]:
                        best[ns] = nv
                        nxt_frontier.add(ns)
            # q = 2D:
            pen2d = pens[2 * D]
            y2d = (base3x1 * inv2[2 * D]) % mod_y
            for ns, kgain in y_trans_eq[y2d][B]:
                nv = cur + kgain - pen2d
                if nv > best[ns]:
                    best[ns] = nv
                    nxt_frontier.add(ns)
        frontier = nxt_frontier

    vals = [v for v in best if v > neg_inf]
    return len(vals), False, min(vals), max(vals)


def exact_8lag_ordered_dp(r_seq: list[int], q_seq: list[int], pass_triples: set[tuple[int, int, int]], D: int = 8) -> int:
    """True brute-force 8-lag ordered schedule DP (no trailing-one grouping, no suffix restriction, no reset):
    Maximizes distinct positive positions 1 <= i_1 < ... < i_C <= N assigned nondecreasing dates
    1 <= j_1 <= ... <= j_C <= N such that j_r - i_r in [h_{j_r}, h_{j_r} + D - 1] and position i_r is not
    certified passing at date j_r."""
    n_steps = len(q_seq)
    inh_hmin = {}
    for (h, t, zr) in pass_triples:
        if (t, zr) not in inh_hmin or h < inh_hmin[(t, zr)]:
            inh_hmin[(t, zr)] = h

    dp = [0] + [-10**9] * n_steps
    for j in range(1, n_steps + 1):
        rj = r_seq[j]
        qj = q_seq[j - 1]
        hj = v3(rj + 1)
        sj = (rj + 1) // (3 ** hj)
        zj = (sj << hj) - 1
        cand = []
        for t in range(D):
            i = j - (hj + t)
            if i < 1:
                continue
            zr = zj % (3 ** (t + 1))
            is_pass = (t >= 1) and ((t, zr) in inh_hmin) and (hj >= inh_hmin[(t, zr)]) and (qj < 2 * D)
            if not is_pass:
                cand.append(i)
        if not cand:
            continue
        cand.sort()
        best_before = dp[0]
        p_ptr = 0
        for i in cand:
            while p_ptr < i:
                if dp[p_ptr] > best_before:
                    best_before = dp[p_ptr]
                p_ptr += 1
            if best_before + 1 > dp[i]:
                dp[i] = best_before + 1
    return max(dp)


def synthesize_r0_for_qword(q_word: list[int], floor_val: int = 1 << 42) -> int:
    """Construct an exact odd integer r_0 >= floor_val realizing any finite 2-adic valuation sequence q_word."""
    c_acc = 0
    s_acc = 0
    pow3 = 1
    cur_r0 = 1
    cur_mod = 2
    for q in q_word:
        pow3 *= 3
        c_next = 3 * c_acc + (1 << s_acc)
        target_mod = 1 << (s_acc + q + 1)
        rhs = ((1 << (s_acc + q)) - c_next) % target_mod
        cur_r0 = (rhs * pow(pow3, -1, target_mod)) % target_mod
        cur_mod = target_mod
        s_acc += q
        c_acc = c_next
    if cur_r0 < floor_val:
        steps = (floor_val - cur_r0 + cur_mod - 1) // cur_mod
        cur_r0 += steps * cur_mod
    return cur_r0


# ==============================================================================
# PART 2: TASK B — CLAIM C08 MULTI-STEP BACKWARD PREDECESSOR-TREE PRUNING
# ==============================================================================

M_GRID = 10**21
ROW_A_PQ = (114208327604, 72057431991)
CUT_A, BITS_A = 18, 104


@lru_cache(None)
def lo_grid(q: int, r: int) -> int:
    b = 100000 * q * (1 << 26)
    x = M_GRID * (b - 69315 * r) // b
    for _ in range(26):
        x = (x * x) // M_GRID
    return max(M_GRID // 2, x)


def precompute_backward_syracuse_words(max_d: int = 5, max_sum_b: int = 15):
    words_by_d = {d: [] for d in range(1, max_d + 1)}

    def dfs(k: int, s_exp: int, c_off: int, word: list[int]):
        if k > 0:
            mod = 3 ** k
            y_res = (c_off * pow(2, -s_exp, mod)) % mod
            words_by_d[k].append((tuple(word), s_exp, c_off, mod, y_res))
        if k == max_d:
            return
        for b in range(1, max_sum_b - s_exp + 1):
            dfs(k + 1, s_exp + b, (c_off << b) + (3 ** k), word + [b])

    dfs(0, 0, 0, [])
    return words_by_d


WORDS_BY_D = precompute_backward_syracuse_words(5, 15)


def rigorous_x_upper(B: int, q: int, w_end: int, h: int) -> int:
    return (B * (1 << h) * M_GRID) // lo_grid(q, w_end) + 1


def compute_survival_mod3m(d: int, B: int, q: int, w_end: int, h: int):
    """Exact depth-d VerifiedBelow-B backward Syracuse predecessor-tree survival modulo 3^d."""
    m3 = 3 ** d if d >= 1 else 3
    if d == 0:
        return 3, [True, False, False], [False, h == 0, h == 0]
    if h >= d + 2:
        return m3, [r % 3 == 0 for r in range(m3)], [False] * m3
    x_max = rigorous_x_upper(B, q, w_end, h)
    killed = [r % 3 == 0 for r in range(m3)]
    for k in range(1, d + 1):
        mk = 3 ** k
        if (x_max << k) - mk >= B * mk:
            continue
        for _, s_exp, c_off, _, y_res in WORDS_BY_D[k]:
            if (x_max << s_exp) - c_off < B * mk:
                for r in range(y_res, m3, mk):
                    killed[r] = True
    marked = [False] * m3
    if h == 0:
        for r in range(m3):
            if not killed[r]:
                marked[r] = True
    else:
        for k in range(1, d + 1):
            mk = 3 ** k
            if ((x_max + 1) << k) < (2 * B) * mk:
                y_res = mk - 1
                for r in range(y_res, m3, mk):
                    if not killed[r]:
                        marked[r] = True
    return m3, killed, marked


def max_prog_hits(indicator: list[bool], m3: int, stride: int, m: int) -> int:
    q_full, rem = divmod(m, m3)
    tot_ones = sum(indicator)
    if rem == 0:
        return q_full * tot_ones
    if tot_ones == (m3 * 2) // 3:
        return m - m // 3
    seq = [1 if indicator[(t * stride) % m3] else 0 for t in range(m3)]
    seq2 = seq + seq[:rem]
    cur = sum(seq2[:rem])
    best = cur
    for i in range(1, m3):
        cur += seq2[i + rem - 1] - seq2[i - 1]
        if cur > best:
            best = cur
    return q_full * tot_ones + best


def run_41_step_dp(rows_init, N, f, ends, q, S, top, tip, phi, mask, limit=6):
    rows = rows_init
    for j in range(N):
        inc = f[j + 1] - f[j]
        sums = [0] * (len(rows) + 1)
        for h in reversed(range(len(rows))):
            sums[h] = sums[h + 1] + (rows[h][0] << (BITS_A * phi[h]))
        out = []
        for H in range(len(rows) + inc - 1):
            h1 = H + 1 - inc
            h2 = h1 + 1
            ordinary = sums[max(0, h1)]
            if H == 0 and inc == 2:
                ordinary -= rows[1][0] << (BITS_A * phi[1])
            if h2 < len(rows):
                ordinary += rows[h2][1] << (BITS_A * phi[h2])
            mk = 0
            if h1 >= 0:
                mk = rows[h1][1] << (BITS_A * phi[h1])
                if h1 == 0:
                    mk += rows[0][0]
                    ordinary -= rows[0][0]
            fee = S * lo_grid(q, ends[j + 1]) * (2 ** H - 1) // (M_GRID * 2 ** H)
            removed = 0
            if inc == 2 and H == 0:
                removed = sum(rows[h][0] << (BITS_A * phi[h]) for h in range(3, limit, 2) if h < len(rows))
            ordinary -= removed
            if j in (0, N - 1):
                jumps = sums[min(len(rows), max(2, h2 + 1))] - removed
                assert ordinary >= jumps
                if j == 0:
                    ordinary += (jumps << (BITS_A * tip)) - jumps
                else:
                    ordinary = jumps + ((ordinary - jumps) << (BITS_A * tip))
                    mk <<= BITS_A * tip
            if inc == 2 and H == 1:
                transfer = sum(rows[h][0] << (BITS_A * phi[h]) for h in range(2, limit, 2) if h < len(rows))
                if j == 0:
                    transfer <<= BITS_A * tip
                assert transfer <= ordinary
                mk += transfer
                ordinary -= transfer
            out.append(tuple(((a << (BITS_A * fee)) >> (BITS_A * phi[H])) & mask for a in (ordinary, mk)))
        rows = out
    return rows


def run_41_step_mod3_tracked_dp(rows_init, N, B, f, ends, q, S, top, tip, phi, mask, d: int):
    """Full 42-slot mod-3^d tracked DP pruning all slots j = 0..41 simultaneously without x0 splitting."""
    cur_states = {0: rows_init}
    for j in range(N):
        inc = f[j + 1] - f[j]
        k_next = min(j + 1, d)
        mod_next = 3 ** k_next
        mod_keep = 3 ** min(j + 1, d - 1)
        inv2 = [pow(2, -a, mod_next) for a in range(CUT_A + N + 5)]
        n_h = len(next(iter(cur_states.values()))) + inc - 1
        kill_tbl, mark_tbl = [], []
        for H in range(n_h):
            _, kl, mk = compute_survival_mod3m(k_next, B, q, ends[j + 1], H)
            kill_tbl.append(kl)
            mark_tbl.append(mk)
        fees = [S * lo_grid(q, ends[j + 1]) * (2 ** H - 1) // (M_GRID * 2 ** H) for H in range(n_h)]
        nxt_raw = {}
        for c, rows in cur_states.items():
            base3c1 = 3 * c + 1
            for h, (r_ord, r_mk) in enumerate(rows):
                if r_ord == 0 and r_mk == 0:
                    continue
                sh_ord = r_ord << (BITS_A * phi[h])
                sh_mk = r_mk << (BITS_A * phi[h])
                max_a = min(h + inc, 2 if h <= 1 else (h + inc))
                if r_ord:
                    for H in range(h + inc - max_a, h + inc):
                        a = h + inc - H
                        r_full = (base3c1 * inv2[a]) % mod_next
                        if kill_tbl[H][r_full]:
                            continue
                        c_next = r_full % mod_keep
                        bucket = nxt_raw.get(c_next)
                        if bucket is None:
                            bucket = [[0, 0] for _ in range(n_h)]
                            nxt_raw[c_next] = bucket
                        val = sh_ord
                        if (j == 0 and a >= 3) or (j == N - 1 and a <= 2):
                            val <<= (BITS_A * tip)
                        if (h == 0 and a == 1) or mark_tbl[H][r_full]:
                            bucket[H][1] += val
                        else:
                            bucket[H][0] += val
                if r_mk:
                    for a in (1, 2):
                        H = h + inc - a
                        if H < 0 or H >= n_h:
                            continue
                        r_full = (base3c1 * inv2[a]) % mod_next
                        if kill_tbl[H][r_full]:
                            continue
                        c_next = r_full % mod_keep
                        bucket = nxt_raw.get(c_next)
                        if bucket is None:
                            bucket = [[0, 0] for _ in range(n_h)]
                            nxt_raw[c_next] = bucket
                        val = sh_mk << (BITS_A * tip) if j == N - 1 else sh_mk
                        if (a == 1) or mark_tbl[H][r_full]:
                            bucket[H][1] += val
                        else:
                            bucket[H][0] += val
        cur_states = {
            c_next: [
                (((bkt[H][0] << (BITS_A * fees[H])) >> (BITS_A * phi[H])) & mask,
                 ((bkt[H][1] << (BITS_A * fees[H])) >> (BITS_A * phi[H])) & mask)
                for H in range(n_h)
            ]
            for c_next, bkt in nxt_raw.items()
        } or {0: [(0, 0)] * n_h}
    n_final = len(next(iter(cur_states.values())))
    merged = [[0, 0] for _ in range(n_final)]
    for bkt in cur_states.values():
        for H in range(n_final):
            merged[H][0] += bkt[H][0]
            merged[H][1] += bkt[H][1]
    return [(merged[H][0], merged[H][1]) for H in range(n_final)]


def eval_row_a(level: int, d: int, mode: str, full_42: bool = False, kill_low_h: int = -1):
    """Exact rational evaluation of Row A (N=41, S=576, tip=360) returning (exact_ceiling_Q, passed_bool)."""
    p, q = ROW_A_PQ
    N, S, tip = 41, 576, 360
    B = level * (1 << 60)
    top = S * 8
    cuts = sorted({-j * p % q for j in range(N + 1)}) + [q]
    credit = 0
    debit = Q(0) if mode == "density" else 0
    size = BITS_A // 8

    phi = [0]
    for h in range(1, CUT_A + N + 1):
        step = S * (2 ** h - 1) // (2 * 2 ** h)
        if h <= 2:
            step = S * (14 if h == 1 else 20) // 100
        phi.append(min(top, phi[-1] + step))
    mask = (1 << (BITS_A * top)) - 1
    m3 = 3 ** d if d >= 1 else 3

    for z, w in zip(cuts, cuts[1:]):
        f = [(z + j * p) // q for j in range(N + 1)]
        ends = [(z + j * p) % q + w - z for j in range(N + 1)]
        width = B * M_GRID * (w - z + 3) * 69315 // (lo_grid(q, w) * 100000 * q)
        scale = m3 * (1 << (f[-1] + 1)) if mode == "density" else 1
        hist = [0] * top

        if mode in ("density", "per_class_plus1"):
            rows_init = []
            for h0 in range(CUT_A):
                init_shift = BITS_A * (S * lo_grid(q, w) * (2 ** h0 - 1) // (M_GRID * 2 ** h0))
                if kill_low_h >= 0:
                    cnt = 0 if h0 <= kill_low_h else 2
                    rows_init.append((cnt << init_shift, 0))
                else:
                    _, killed, marked = compute_survival_mod3m(d, B, q, w, h0)
                    if h0 == 0:
                        rows_init.append((sum(not k for k in killed) << init_shift, 0))
                    else:
                        cu = sum((not killed[r]) and (not marked[r]) for r in range(m3))
                        cm = sum((not killed[r]) and marked[r] for r in range(m3))
                        rows_init.append((cu << init_shift, cm << init_shift))
            if full_42:
                rows_out = run_41_step_mod3_tracked_dp(rows_init, N, B, f, ends, q, S, top, tip, phi, mask, d)
            else:
                rows_out = run_41_step_dp(rows_init, N, f, ends, q, S, top, tip, phi, mask)
            for H, pair in enumerate(rows_out):
                tot_poly = pair[0] + pair[1]
                if not tot_poly:
                    continue
                cap = (width + 1) * (1 << H) if mode == "density" else (((width + 1) * (1 << H)) // (m3 * (1 << (f[-1] + 1))) + 1)
                data = tot_poly.to_bytes(size * top, "little")
                for i in range(top):
                    c_i = int.from_bytes(data[size * i:size * (i + 1)], "little")
                    if c_i:
                        hist[i] += cap * c_i
        elif mode == "discrete_clean":
            lumped_rows = [(0, 0)] * CUT_A
            has_lumped = False
            special_runs = []
            for h0 in range(CUT_A):
                _, killed, _ = compute_survival_mod3m(d, B, q, w, h0)
                init_shift = BITS_A * (S * lo_grid(q, w) * (2 ** h0 - 1) // (M_GRID * 2 ** h0))
                cnt_surv = sum(not k for k in killed)
                if cnt_surv == (2 * m3) // 3:
                    lumped_rows[h0] = (1 << init_shift, 0)
                    has_lumped = True
                else:
                    ind = [not k for k in killed]
                    if any(ind):
                        r_in = [(0, 0)] * CUT_A
                        r_in[h0] = (1 << init_shift, 0)
                        special_runs.append((h0, ind, r_in))
            if has_lumped:
                rows_out = run_41_step_dp(lumped_rows, N, f, ends, q, S, top, tip, phi, mask)
                for H, pair in enumerate(rows_out):
                    tot_poly = pair[0] + pair[1]
                    if not tot_poly:
                        continue
                    m = (width + 1) * (1 << H) // (1 << (f[-1] + 1)) + 1
                    cap = m - m // 3
                    data = tot_poly.to_bytes(size * top, "little")
                    for i in range(top):
                        c_i = int.from_bytes(data[size * i:size * (i + 1)], "little")
                        if c_i:
                            hist[i] += cap * c_i
            for h0, ind, r_in in special_runs:
                rows_out = run_41_step_dp(r_in, N, f, ends, q, S, top, tip, phi, mask)
                for H, pair in enumerate(rows_out):
                    tot_poly = pair[0] + pair[1]
                    if not tot_poly:
                        continue
                    m = (width + 1) * (1 << H) // (1 << (f[-1] + 1)) + 1
                    stride = pow(2, h0 + f[-1] - H + 1, m3)
                    cap = max_prog_hits(ind, m3, stride, m)
                    data = tot_poly.to_bytes(size * top, "little")
                    for i in range(top):
                        c_i = int.from_bytes(data[size * i:size * (i + 1)], "little")
                        if c_i:
                            hist[i] += cap * c_i

        left = scale * (w - z)
        target = top
        for i, a in enumerate(hist):
            left -= a
            if left <= 0:
                target = max(i, tip)
                break
        cost = sum((target - i) * hist[i] for i in range(target))
        credit += (target - tip) * (w - z)
        debit += Q(cost, scale) if scale > 1 else cost

    need = credit - debit - 2 * N * top - N * tip
    slots = N + 1
    upper = Q(50000000, 69314718) / Q(999999999, 1000000000) - Q(need, q * slots * S)
    delta = Q(p * 69314718055994530941723212145817 - q * 109861228866810969139524523692253, 10 ** 32)
    required = 3 * B * delta / q
    return Q(level, 1) * upper / required, upper < required


# ==============================================================================
# MAIN EXECUTION & ASSERTIONS
# ==============================================================================

def main():
    t_start = time.perf_counter()
    print("=== WAVE-6 TRACK 7 EXACT VERIFICATION SUITE ===", flush=True)

    # --------------------------------------------------------------------------
    # TASK A.1: Recover exact 496 keys, detect 5 unsound h=0 keys, & certify uniformly
    # --------------------------------------------------------------------------
    print("\n[Task A.1] Recovering & uniformly certifying the 496 pass keys (D=8, H=2)...", flush=True)
    policy_q, policy_s = build_policy_charges()
    buckets_by_t = {}
    for t in range(8):
        bkt, mod5, mod7 = build_Um_bucketed(t, 13)
        buckets_by_t[t] = bkt
        assert mod5 == t + 2, f"Expected max_od(f<=5) == {t+2}, got {mod5}"
        assert mod7 == t + 3, f"Expected max_od(f<=7) == {t+3}, got {mod7}"
    print("  Verified exact U_{3^t} odd-departure stabilization laws: max_od(f<=5) = t + 2, max_od(f<=7) = t + 3 for t=0..7.")

    records = {}
    for h in range(3):
        for t in range(1, 8):
            for zr in range(3 ** (t + 1)):
                if zr % 3 == 2 or (h == 0 and zr % 3 == 0):
                    continue
                ok, f0, w = check_single_mid_fast_f5(make_rep_y(h, t, zr, 1 << 38), h + t, policy_s, 5, 8)
                if ok:
                    records[(h, t, zr)] = (f0, w)

    utz_raw_514 = {(t, zr) for (_, t, zr) in records}
    assert len(records) == 1307 and len(utz_raw_514) == 514

    sound_triples = set()
    unsound_h0 = []
    for (h, t, zr), (f0, w) in sorted(records.items()):
        if all(check_single_mid_fast_f5(make_rep_y(hp, t, zr, 1 << 38), hp + t, policy_s, 5, 8)[0] for hp in range(h + 1, 5)):
            sound_triples.add((h, t, zr))
        else:
            unsound_h0.append(((h, t, zr), f0, w))

    assert len(unsound_h0) == 5
    print(f"  Raw f0<=5 keys: 514 unique (t, zr) (1,307 triples). Detected 5 trailing-one-unsound h=0 keys:")
    for item in unsound_h0:
        print(f"    unsound key {item[0]} (f0={item[1]}, witness={item[2]}): passes at h=0, FAILS at h=1!")

    utz_min_h = {}
    for (h, t, zr) in sorted(sound_triples):
        utz_min_h.setdefault((t, zr), h)
    assert len(utz_min_h) == 509

    keys_496 = {(t, zr) for (t, zr), hm in utz_min_h.items() if records[(hm, t, zr)][0] <= hm + t}
    triples_1269 = {(h, t, zr) for (t, zr) in keys_496 for h in range(utz_min_h[(t, zr)], 3)}
    assert len(keys_496) == 496 and len(triples_1269) == 1269
    print(f"  Recovered exact 496 trailing-one-stable keys (f0 <= h_min + t), expanding to 1,269 (h<=2) triples.")

    # Uniform exact Fraction + U_{3^t} tail proof across h in {h_min..3} (which by max_od(f<=7) = t + 3 proves ALL h' -> infinity!):
    triples_to_h3 = triples_1269 | {(3, t, zr) for (t, zr) in keys_496}
    assert len(triples_to_h3) == 1765
    ok_16k = sum(
        1 for (h, t, zr) in triples_to_h3
        if certify_triple_uniform_exact(h, t, zr, 16384, buckets_by_t, policy_q, 7, 13)
    )
    ok_36 = sum(
        1 for (h, t, zr) in triples_1269
        if certify_triple_uniform_exact(h, t, zr, 1 << 36, buckets_by_t, policy_q, 7, 13)
    )
    assert ok_16k == 1765 and ok_36 == 1269
    print(f"  Uniform exact Fraction + infinite-f tail proof PASSED: {ok_36}/1269 (y>=2^36) and {ok_16k}/1765 (all h'>=h_min to inf, y>=16384)!")

    # --------------------------------------------------------------------------
    # TASK A.2: Exact Age-b Automaton Replay (#13191)
    # --------------------------------------------------------------------------
    print("\n[Task A.2] Running exact age-b Bellman-Ford automaton (#13191)...", flush=True)
    r8_496 = run_age_automaton_13191(8, 2, 3, triples_1269)
    r7_496 = run_age_automaton_13191(7, 2, 4, {k for k in triples_1269 if k[1] <= 6})
    r8_f4 = run_age_automaton_13191(8, 2, 3, {k for k in triples_1269 if records[(utz_min_h[(k[1], k[2])], k[1], k[2])][0] <= 4})
    print(f"  D=8, H=2, K=3 (496 keys) -> states={r8_496[0]} (expected 21*3^8 = {21 * 3**8}), conv={r8_496[1]}, min={r8_496[2]}, max={r8_496[3]}")
    print(f"  D=7, H=2, K=4 (t<=6 sub) -> states={r7_496[0]} (expected 19*3^7 = {19 * 3**7}), conv={r7_496[1]}, min={r7_496[2]}, max={r7_496[3]}")
    print(f"  D=8, H=2, K=3 (f0<=4)    -> conv={r8_f4[1]} (f0=5 keys are strictly required for convergence!)")
    assert r8_496 == (137781, True, -44, 3)
    assert r7_496 == (41553, True, -51, 3)
    assert r8_f4[1] is False

    # Exact integer proof of 4/3 * (E - N) + 1 < 0.78 * N + 1 for all odd trajectories >= 16384:
    # (4/3)*(E/N - 1) < 39/50  <=>  E/N < 317/200  <=>  (3 + 1/16384)^200 < 2^317  <=>  49153^200 < 2^(317 + 2800) = 2^3117
    assert (3 * 16384 + 1) ** 200 < (1 << 3117)
    print("  Verified exact integer power bound 49153^200 < 2^3117 ==> (4/3)*(E - N) + 1 < 0.78*N + 1 for all sites >= 16,384.")

    # --------------------------------------------------------------------------
    # TASK A.3: Brute-Force 8-Lag Ordered DP Stress-Test (Real + Adversarial)
    # --------------------------------------------------------------------------
    print("\n[Task A.3] Stress-testing against true brute-force 8-lag ordered DP...", flush=True)
    max_excess_real = -999
    real_hits = 0
    for idx in range(500):
        r0 = (1 << 36) + 1 + 2 * idx
        r_seq = [r0]
        q_seq = []
        cur = r0
        for _ in range(40):
            nxt = 3 * cur + 1
            q = (nxt & -nxt).bit_length() - 1
            cur = nxt >> q
            r_seq.append(cur)
            q_seq.append(q)
            hj = v3(cur + 1)
            zj = (((cur + 1) // (3 ** hj)) << hj) - 1
            for t in range(1, 8):
                zr = zj % (3 ** (t + 1))
                if (t, zr) in keys_496 and hj >= utz_min_h[(t, zr)]:
                    real_hits += 1
                    if idx < 25:
                        assert check_single_mid_fast_f5(cur, hj + t, policy_s, 5, 8)[0]
        c_true = exact_8lag_ordered_dp(r_seq, q_seq, triples_1269, 8)
        max_excess_real = max(max_excess_real, 3 * c_true - 4 * (sum(q_seq) - len(q_seq)))

    adv_q_words = [
        [2] * 35,
        [1, 2] * 20,
        [2, 1, 1, 1] * 10,
        [3, 1, 1, 1, 1] * 8,
        [4, 1, 1, 1, 2, 1, 1] * 6,
        [1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 3, 1, 1, 1, 1],
        [2, 2, 16, 1, 1, 1, 2, 2, 17, 1, 1, 1, 2, 2],
        [16, 2, 17, 2, 18, 1, 1, 1, 2, 1, 2],
        [2, 2, 4, 1, 1, 1, 2, 2, 4, 1, 1, 1],
    ]
    max_excess_adv = -999
    for qw in adv_q_words:
        r_base = synthesize_r0_for_qword(qw, 1 << 42)
        step2 = 1 << (sum(qw) + 1)
        for k3 in range(27):
            r0 = r_base + k3 * step2
            r_seq = [r0]
            cur = r0
            for q in qw:
                cur = (3 * cur + 1) >> q
                r_seq.append(cur)
            c_true = exact_8lag_ordered_dp(r_seq, qw, triples_1269, 8)
            max_excess_adv = max(max_excess_adv, 3 * c_true - 4 * (sum(qw) - len(qw)))

    print(f"  500 real trajectories (>2^36, N=40, {real_hits} key hits): max(3*C_true - 4*(E-N)) = {max_excess_real} <= 3.")
    print(f"  243 adversarial synthetic trajectories (long q=1, h>=3, q=16, q=17): max(3*C_true - 4*(E-N)) = {max_excess_adv} <= 3.")
    assert max_excess_real <= 3 and max_excess_adv <= 3

    # --------------------------------------------------------------------------
    # TASK B: Claim C08 Multi-Step Backward Predecessor-Tree Pruning Prototype
    # --------------------------------------------------------------------------
    print("\n[Task B.1] Verifying pure modular survival (without VerifiedBelow B) & d=0 baseline...", flush=True)
    # Pure modular check: for every d in 1..5, every non-multiple of 3 mod 3^d has at least one d-step odd Syracuse predecessor not div by 3
    for d in range(1, 6):
        m3 = 3 ** d
        surv_unbounded = 0
        for r in range(m3):
            if r % 3 == 0:
                continue
            # Even shortcut predecessor 2^d * r is NEVER divisible by 3; check odd Syracuse predecessors too:
            has_syr = any(
                (((r << s_exp) - c_off) // m3) % 3 != 0
                for _, s_exp, c_off, _, y_res in WORDS_BY_D[d]
                if r == y_res
            )
            assert has_syr
            surv_unbounded += 1
        assert Q(surv_unbounded, m3) == Q(2, 3)
    print("  Verified pure modular d-step backward survival (without VerifiedBelow B) = 2/3 identically for all d=1..5.")

    c_2159, ok_2159 = eval_row_a(2159, 0, "discrete_clean")
    c_2158, ok_2158 = eval_row_a(2158, 0, "discrete_clean")
    assert ok_2159 and (not ok_2158)
    print(f"  Baseline d=0 (whole.py match): level=2159 -> {float(c_2159):.6f} (PASS), level=2158 -> {float(c_2158):.6f} (FAIL).")

    print("\n[Task B.2] Entry-only depth-d backward pruning on Row A (level=2075, N=41, S=576, tip=360)...", flush=True)
    p_a, q_a = ROW_A_PQ
    b_2075 = 2075 * (1 << 60)
    entry_results = {}
    for d in range(0, 6):
        m3, kl0, _ = compute_survival_mod3m(d, b_2075, q_a, q_a // 2, 0)
        _, kl1, _ = compute_survival_mod3m(d, b_2075, q_a, q_a // 2, 1)
        f0_mid = Q(sum(not k for k in kl0), m3)
        f1_mid = Q(sum(not k for k in kl1), m3)
        c_dens, ok_dens = eval_row_a(2075, d, "density")
        c_disc, ok_disc = eval_row_a(2075, d, "discrete_clean")
        c_plus1, _ = eval_row_a(2075, d, "per_class_plus1")
        entry_results[d] = (c_dens, c_disc, c_plus1)
        assert (not ok_dens) and (not ok_disc) and c_dens > Q(2114, 1)
        print(
            f"  d={d} (mod {m3:3d}): surv_mid(h0=0,1)=({str(f0_mid):6s}, {str(f1_mid):6s}) ; "
            f"density={float(c_dens):9.4f} ; discrete_win={float(c_disc):9.4f} ; per_class_+1={float(c_plus1):9.4f}",
            flush=True,
        )

    # Verify clean discrete improvement at d=1 (mod 3): passes at 2153, fails at 2152!
    c_d1_2153, ok_d1_2153 = eval_row_a(2153, 1, "discrete_clean")
    c_d1_2152, ok_d1_2152 = eval_row_a(2152, 1, "discrete_clean")
    assert ok_d1_2153 and (not ok_d1_2152)
    print(f"  Optimal discrete d=1 (mod 3) minimal passing integer level: 2153 -> {float(c_d1_2153):.6f} (PASS), 2152 -> {float(c_d1_2152):.6f} (FAIL).")

    print("\n[Task B.3] Full 42-slot mod-3^d tracked DP pruning (d=1..3, level=2075) & counterfactual floors...", flush=True)
    for d in (1, 2, 3):
        c_42, ok_42 = eval_row_a(2075, d, "density", full_42=True)
        assert (not ok_42) and c_42 > Q(2115, 1)
        diff = float(entry_results[d][0] - c_42)
        print(f"  42-slot tracked d={d} (mod {3**d:2d}): density={float(c_42):9.4f} (internal-slot extra gain = {diff:+.4f})", flush=True)

    cf_h0, ok_cf0 = eval_row_a(2075, 0, "density", kill_low_h=0)
    cf_h1, ok_cf1 = eval_row_a(2075, 0, "density", kill_low_h=1)
    cf_h2, ok_cf2 = eval_row_a(2075, 0, "density", kill_low_h=2)
    assert (not ok_cf0) and (not ok_cf1) and ok_cf2
    print(f"  Counterfactual delete 100% of h0<=0 (all x0 < 2B): density = {float(cf_h0):.4f} (> 2075, FAIL)")
    print(f"  Counterfactual delete 100% of h0<=1 (all x0 < 4B): density = {float(cf_h1):.4f} (> 2075, FAIL)")
    print(f"  Counterfactual delete 100% of h0<=2 (all x0 < 8B): density = {float(cf_h2):.4f} (< 2075, PASS)")

    print(f"\nALL WAVE-6 TRACK 7 EXACT ASSERTIONS PASSED in {time.perf_counter() - t_start:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
