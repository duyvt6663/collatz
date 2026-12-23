#!/usr/bin/env python3
"""Wave-9 Exact-Arithmetic Verification & Witness Extraction Suite:
  Task A — Claim C08 Horizon Sweep (N = 38..118), Continuous-vs-Discrete Phase Transition,
           Higher-Denominator Convergent/Semiconvergent Diophantine Sweep & Farey Dichotomy,
           plus New Lean Window Thresholds on Row A (2159 -> 2152) and Row B (25529 -> 25468).
  Task B — Exact Zero-Truncation Rational Certificate & Explicit Witness Chains for W1726
           (#13116 on N4377: x = 7733014687, b = 32, shortened H = 112 vs full H = 120).

Run with: python3 -I -B wave9_c08_horizon_and_w1726.py
100% exact integer / rational arithmetic (int, fractions.Fraction, math.isqrt).
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
import time

assert __debug__, "Run with assertions enabled (no -O)!"

# ==============================================================================
# PART A: CLAIM C08 HORIZON SWEEP (N > 41) & HIGHER-DENOMINATOR DIOPHANTINE GRIDS
# ==============================================================================

M_GRID = 10**21
UNIT = 1 << 60

P_A, Q_A = 114208327604, 72057431991
P_22, Q_22 = 103768467013, 65470613321
P_B, Q_B = 217976794617, 137528045312

LEAN_LN2_LO = Q(69314718055994530941723212145817, 10**32)
LEAN_LN2_HI = Q(69314718055994530941723212145818, 10**32)
LEAN_LN3_LO = Q(109861228866810969139524523692252, 10**32)
LEAN_LN3_HI = Q(109861228866810969139524523692253, 10**32)


def atanh_bounds(t: Q, terms: int):
    s = sum(t ** (2 * j + 1) / (2 * j + 1) for j in range(terms))
    tail = t ** (2 * terms + 1) / ((2 * terms + 1) * (1 - t * t))
    return s, s + tail


_a2, _b2 = atanh_bounds(Q(1, 3), 45)
_c3, _d3 = atanh_bounds(Q(1, 5), 35)
LN2_LO, LN2_HI = 2 * _a2, 2 * _b2
LN3_LO, LN3_HI = 2 * _a2 + 2 * _c3, 2 * _b2 + 2 * _d3
assert LN2_LO < LEAN_LN2_LO < LEAN_LN2_HI < LN2_HI or (
    abs(LN2_LO - LEAN_LN2_LO) < Q(1, 10**31)
)


@lru_cache(None)
def lo_grid(q: int, r: int) -> int:
    """Exact replica of WindowPrice.lean `lo` lower bound on exp(-(r/q) ln 2) * 10^21."""
    b = 100000 * q * (1 << 26)
    x = M_GRID * (b - 69315 * r) // b
    for _ in range(26):
        x = (x * x) // M_GRID
    return max(M_GRID // 2, x)


def rigorous_x_upper(B: int, q: int, w_end: int, h: int) -> int:
    return (B * (1 << h) * M_GRID) // lo_grid(q, w_end) + 1


def min_cut_for_top(S: int, top: int) -> int:
    acc = 0
    h = 0
    while acc < top:
        h += 1
        step = S * ((1 << h) - 1) // (2 * (1 << h))
        if h <= 2:
            step = min(step, S * (14 if h == 1 else 20) // 100)
        acc += step
    return h


def run_window_step_dp(rows_init, N, f, ends, q, S, top, tip, phi, bits, mask, limit=6):
    """Exact replica of WindowSieve.lean `step` packed polynomial transition."""
    rows = rows_init
    for j in range(N):
        inc = f[j + 1] - f[j]
        sums = [0] * (len(rows) + 1)
        for h in reversed(range(len(rows))):
            sums[h] = sums[h + 1] + (rows[h][0] << (bits * phi[h]))
        out = []
        for H in range(len(rows) + inc - 1):
            h1 = H + 1 - inc
            h2 = h1 + 1
            ordinary = sums[max(0, h1)]
            if H == 0 and inc == 2:
                ordinary -= rows[1][0] << (bits * phi[1])
            if h2 < len(rows):
                ordinary += rows[h2][1] << (bits * phi[h2])
            mk = 0
            if h1 >= 0:
                mk = rows[h1][1] << (bits * phi[h1])
                if h1 == 0:
                    mk += rows[0][0]
                    ordinary -= rows[0][0]
            fee = S * lo_grid(q, ends[j + 1]) * ((1 << H) - 1) // (M_GRID * (1 << H))
            removed = 0
            if inc == 2 and H == 0:
                removed = sum(rows[h][0] << (bits * phi[h]) for h in range(3, limit, 2) if h < len(rows))
            ordinary -= removed
            if j in (0, N - 1):
                jumps = sums[min(len(rows), max(2, h2 + 1))] - removed
                assert ordinary >= jumps
                if j == 0:
                    ordinary += (jumps << (bits * tip)) - jumps
                else:
                    ordinary = jumps + ((ordinary - jumps) << (bits * tip))
                    mk <<= bits * tip
            if inc == 2 and H == 1:
                transfer = sum(rows[h][0] << (bits * phi[h]) for h in range(2, limit, 2) if h < len(rows))
                if j == 0:
                    transfer <<= bits * tip
                assert transfer <= ordinary
                mk += transfer
                ordinary -= transfer
            out.append(tuple(((a << (bits * fee)) >> (bits * phi[H])) & mask for a in (ordinary, mk)))
        rows = out
    return rows


def add_poly_to_hists(poly: int, bits: int, size: int, top: int, h1, w1: int, h2, w2: int, h3, w3: int):
    if not poly:
        return
    i_min = ((poly & -poly).bit_length() - 1) // bits
    i_lim = min(top, (poly.bit_length() + bits - 1) // bits)
    span = i_lim - i_min
    if span <= 0:
        return
    shifted = poly >> (bits * i_min)
    data = shifted.to_bytes(size * span, "little")
    for off in range(span):
        c_i = int.from_bytes(data[size * off:size * (off + 1)], "little")
        if c_i:
            idx = i_min + off
            h1[idx] += w1 * c_i
            h2[idx] += w2 * c_i
            h3[idx] += w3 * c_i


def eval_window_ceilings(p: int, q: int, N: int, level: int, S: int = 576, tip: int = 360,
                         cut: int = 18, top: int = 4608):
    """Evaluates continuous-density `dens_d1`, discrete `disc_d0` (CyclesWhole.lean),
    and discrete `disc_d1` (h0 = 0 mod-3 singleton {1 mod 3} pruning) in a single pass.
    """
    B = level * UNIT
    cuts = sorted({(-j * p) % q for j in range(N + 1)}) + [q]
    phi = [0]
    for h in range(1, cut + N + 5):
        step = S * ((1 << h) - 1) // (2 * (1 << h))
        if h <= 2:
            step = min(step, S * (14 if h == 1 else 20) // 100)
        phi.append(min(top, phi[-1] + step))
    assert phi[cut] == top <= N * (S // 4), f"Invalid (cut={cut}, top={top}) at N={N}, S={S}"

    max_f = (cuts[-2] + N * p) // q + 1
    bits = ((cut + max_f + 16) // 8) * 8
    assert cut * (1 << (cut + max_f)) < (1 << bits)
    size = bits // 8
    mask = (1 << (bits * top)) - 1

    cred_dens = cred_d0 = cred_d1 = 0
    deb_dens = Q(0)
    deb_d0 = deb_d1 = 0
    max_t_dens = max_t_d1 = 0
    max_wr = Q(0)
    singleton_cells = 0

    for z, w in zip(cuts, cuts[1:]):
        f = [(z + j * p) // q for j in range(N + 1)]
        ends = [(z + j * p) % q + w - z for j in range(N + 1)]
        assert z < w <= q and max(ends) <= q
        width = B * M_GRID * (w - z + 3) * 69315 // (lo_grid(q, w) * 100000 * q)
        wr = Q(width + 1, 1 << (f[-1] + 1))
        if wr > max_wr:
            max_wr = wr

        x_max0 = rigorous_x_upper(B, q, w, 0)
        h0_singleton = (2 * x_max0 - 1) < 3 * B
        if h0_singleton:
            singleton_cells += 1
        assert (2 * rigorous_x_upper(B, q, w, 1) - 1) >= 3 * B

        scale_dens = 3 * (1 << (f[-1] + 1))
        hist_dens = [0] * top
        hist_d0 = [0] * top
        hist_d1 = [0] * top

        if not h0_singleton:
            rows_init = [
                (1 << (bits * (S * lo_grid(q, w) * ((1 << h0) - 1) // (M_GRID * (1 << h0)))), 0)
                for h0 in range(cut)
            ]
            rows_out = run_window_step_dp(rows_init, N, f, ends, q, S, top, tip, phi, bits, mask)
            for H, pair in enumerate(rows_out):
                tot_poly = pair[0] + pair[1]
                if tot_poly:
                    cap_dens = 2 * (width + 1) * (1 << H)
                    m = (width + 1) * (1 << H) // (1 << (f[-1] + 1)) + 1
                    cap_d = m - m // 3
                    add_poly_to_hists(tot_poly, bits, size, top, hist_dens, cap_dens, hist_d0, cap_d, hist_d1, cap_d)
        else:
            rows_ge1 = [(0, 0)] + [
                (1 << (bits * (S * lo_grid(q, w) * ((1 << h0) - 1) // (M_GRID * (1 << h0)))), 0)
                for h0 in range(1, cut)
            ]
            rows_0 = [(1, 0), (0, 0)]
            out_ge1 = run_window_step_dp(rows_ge1, N, f, ends, q, S, top, tip, phi, bits, mask)
            out_0 = run_window_step_dp(rows_0, N, f, ends, q, S, top, tip, phi, bits, mask)
            for H, p_ge1 in enumerate(out_ge1):
                t_ge1 = p_ge1[0] + p_ge1[1]
                if t_ge1:
                    m = (width + 1) * (1 << H) // (1 << (f[-1] + 1)) + 1
                    cap_2 = m - m // 3
                    cap_dens_2 = 2 * (width + 1) * (1 << H)
                    add_poly_to_hists(t_ge1, bits, size, top, hist_dens, cap_dens_2, hist_d0, cap_2, hist_d1, cap_2)
            for H, p_0 in enumerate(out_0):
                t_0 = p_0[0] + p_0[1]
                if t_0:
                    m = (width + 1) * (1 << H) // (1 << (f[-1] + 1)) + 1
                    cap_2 = m - m // 3
                    cap_1 = (m + 2) // 3
                    cap_dens_1 = (width + 1) * (1 << H)
                    add_poly_to_hists(t_0, bits, size, top, hist_dens, cap_dens_1, hist_d0, cap_2, hist_d1, cap_1)

        for mode_idx, (hist, sc) in enumerate(((hist_dens, scale_dens), (hist_d0, 1), (hist_d1, 1))):
            left = sc * (w - z)
            target = top
            for i, a in enumerate(hist):
                left -= a
                if left <= 0:
                    target = max(i, tip)
                    break
            cost = sum((target - i) * hist[i] for i in range(target))
            if mode_idx == 0:
                cred_dens += (target - tip) * (w - z)
                deb_dens += Q(cost, sc)
                if target > max_t_dens:
                    max_t_dens = target
            elif mode_idx == 1:
                cred_d0 += (target - tip) * (w - z)
                deb_d0 += cost
            else:
                cred_d1 += (target - tip) * (w - z)
                deb_d1 += cost
                if target > max_t_d1:
                    max_t_d1 = target

    slots = N + 1
    base_const = Q(50000000, 69314718) / Q(999999999, 1000000000)
    delta = p * LEAN_LN2_LO - q * LEAN_LN3_HI
    assert delta > 0
    required = 3 * B * delta / q

    res = {}
    for name, cred, deb in (("dens_d1", cred_dens, deb_dens), ("disc_d0", cred_d0, deb_d0), ("disc_d1", cred_d1, deb_d1)):
        need = cred - deb - 2 * N * top - N * tip
        upper = base_const - Q(need, q * slots * S)
        res[name] = (Q(level, 1) * upper / required, upper, need, upper < required)
    return res, max_wr, max_t_dens, max_t_d1, singleton_cells


def cf_convergents_log2_3():
    lo, hi = LN3_LO / LN2_HI, LN3_HI / LN2_LO
    cf, convs = [], []
    h0, h1, k0, k1 = 0, 1, 1, 0
    for idx in range(32):
        a = lo.numerator // lo.denominator
        if a != hi.numerator // hi.denominator:
            break
        cf.append(a)
        convs.append((idx, a, h0, k0, h1, k1, a * h1 + h0, a * k1 + k0))
        h0, h1 = h1, a * h1 + h0
        k0, k1 = k1, a * k1 + k0
        lo, hi = 1 / (hi - a), 1 / (lo - a)
    return cf, convs


# ==============================================================================
# PART B: EXACT ZERO-TRUNCATION SOLVER & WITNESS VERIFIER FOR W1726 (#13116)
# ==============================================================================

A_VAL = Q(35, 12)
F_VAL = Q(176, 175)
ETA_VAL = Q(1214, 10000000)
G_VAL = Q(1457, 500)  # 2.914
INT_SHIFT = 96


def T_short(n: int) -> int:
    return (3 * n + 1) >> 1 if (n & 1) else (n >> 1)


def exact_frac_sum(vals):
    if not vals:
        return Q(0, 1)
    cur = list(vals)
    while len(cur) > 1:
        nxt = [cur[i] + cur[i + 1] for i in range(0, len(cur) - 1, 2)]
        if len(cur) & 1:
            nxt.append(cur[-1])
        cur = nxt
    return cur[0]


def frac_interval_96(q: Q):
    ns = q.numerator << INT_SHIFT
    d = q.denominator
    lo = ns // d
    hi = lo if (ns % d == 0) else (lo + 1)
    return lo, hi


def round_2048_dyadic(num: int, den: int) -> Q:
    if num >= den:
        return Q(1, 1)
    k = 11
    scaled_num = num << 22
    low = (1 << 20) * den
    while scaled_num < low:
        k += 1
        scaled_num <<= 2
    m = isqrt(scaled_num // den)
    assert 1024 <= m < 2048
    return Q(m, 1 << k)


def round_2048_fixed(num: int, den: int) -> Q:
    if num >= den:
        return Q(1, 1)
    return Q(isqrt((num << 22) // den), 2048)


def triple_info(u: int, M: int, R: int):
    rem = u % 3
    if rem == 2:
        w, is_mid = u, True
    elif rem == 1:
        w, is_mid = u + 1, False
    else:
        w, is_mid = u - 1, False
    t = (2 * w - 1) // 3
    if (t & 1) == 0 or t < M or w >= R:
        return False, is_mid, w, t
    return True, is_mid, w, t


def weight_c(w: int, M: int, dyadic: bool = True) -> Q:
    r = round_2048_dyadic(3 * M, w + 1) if dyadic else round_2048_fixed(3 * M, w + 1)
    return Q(M, 2 * (w + 1)) * r


def trace_orbit(x: int, M: int, max_steps: int = 350):
    pts = [x]
    odds = [0]
    first_drop = None
    cur = x
    for s in range(1, max_steps + 1):
        od = cur & 1
        cur = T_short(cur)
        pts.append(cur)
        odds.append(odds[-1] + od)
        if first_drop is None and cur < M:
            first_drop = s
    return pts, odds, first_drop


def jump_dest(u: int, e: int, k: int, D: int, R: int):
    tz = (u & -u).bit_length() - 1
    t = u >> tz
    nxt_v = (3 * t + 1) >> 1
    nxt_e = e + tz + 1
    nxt_k = k + 1
    stop = (nxt_e >= D) or (nxt_v >= R)
    return stop, nxt_e, nxt_k, nxt_v


class ExactProtocolInstance:
    def __init__(self, x: int, b: int, H: int, D: int, dyadic: bool = True):
        self.x = x
        self.b = b
        self.M = 1 << b
        self.R = (1 << 18) * (self.M ** 3)
        self.H = H
        self.D = D
        self.dyadic = dyadic
        pts, odds, first_drop = trace_orbit(x, self.M, H + 90)
        assert pts[0] >= self.M and (first_drop is None or first_drop > H)
        self.y = pts[H]
        self.K = odds[H]
        self.first_drop = first_drop
        self.cells = {}
        self.weight_cache = {}
        self.max_w_over_M = Q(0)
        self.pow3 = [3 ** i for i in range(self.K + 2)]
        self.back_grid = {(0, 0): [self.y]}

    def _get_back_grid(self, f: int, o: int):
        key = (f, o)
        if key in self.back_grid:
            return self.back_grid[key]
        M = self.M
        for fi in range(f + 1):
            for oi in range(o + 1):
                if (fi, oi) in self.back_grid:
                    continue
                res = []
                if fi > 0:
                    for w in self.back_grid[(fi - 1, oi)]:
                        res.append(w << 1)
                if oi > 0:
                    for w in self.back_grid[(fi, oi - 1)]:
                        num = (w << 1) - 1
                        if num % 3 == 0:
                            z = num // 3
                            if (z & 1) == 1 and z >= M:
                                res.append(z)
                self.back_grid[(fi, oi)] = res
        return self.back_grid[key]

    def _band_for_target(self, z: int, n1: int, h1: int):
        M = self.M
        p3 = self.pow3[h1]
        z_sh = z << n1
        u_hi = z_sh // p3
        if u_hi < M:
            return 1, 0
        if h1 == 0:
            return u_hi, u_hi
        d0 = 3 * M + 1
        u_lo0 = max(M, (z_sh * (d0 - h1)) // (p3 * d0))
        if u_hi - u_lo0 <= 32:
            return u_lo0, u_hi
        f1 = n1 - h1
        m_back = ((z << h1) * (d0 - h1)) // (p3 * d0)
        m_fwd = u_lo0 >> f1
        M1 = max(M, m_back, m_fwd)
        if M1 > M:
            d1 = 3 * M1 + 1
            return max(u_lo0, M1, (z_sh * (d1 - h1)) // (p3 * d1)), u_hi
        return u_lo0, u_hi

    def _find_cell_survivors(self, n: int, h: int):
        M, R, y = self.M, self.R, self.y
        if h < 0 or h > n:
            return [], 0
        f = n - h
        u_lo, u_hi = self._band_for_target(y, n, h)
        if u_lo > u_hi:
            return [], 0
        if u_hi - u_lo <= 4000 or (f > 34 and u_hi - u_lo <= 150000):
            survivors = []
            for u in range(u_lo, u_hi + 1):
                ok, is_mid, w, _ = triple_info(u, M, R)
                if not ok:
                    continue
                cur, oc, valid = u, 0, True
                for _ in range(n):
                    if cur & 1:
                        if oc == h:
                            valid = False
                            break
                        oc += 1
                        cur = (3 * cur + 1) >> 1
                    else:
                        cur >>= 1
                        if cur < M:
                            valid = False
                            break
                if valid and cur == y and oc == h:
                    survivors.append((u, is_mid, w))
            return survivors, u_hi - u_lo + 1

        raw_preds = self._get_back_grid(f, h)
        survivors = []
        for u in raw_preds:
            ok, is_mid, w, _ = triple_info(u, M, R)
            if ok:
                survivors.append((u, is_mid, w))
        survivors.sort()
        return survivors, len(raw_preds)

    def get_cell(self, e: int, k: int):
        key = (e, k)
        if key in self.cells:
            return self.cells[key]
        assert 0 <= e < self.D and 0 <= k <= min(e, self.K - 1)
        n = self.H - 1 - e
        h = self.K - 1 - k
        M = self.M

        survivors, scan_cnt = self._find_cell_survivors(n, h)
        listed = []
        is_mid_map = {}
        contrib_map = {}
        lo_map = {}
        hi_map = {}
        cur_states = []
        for u, is_mid, w in survivors:
            listed.append(u)
            is_mid_map[u] = is_mid
            wkey = (w, is_mid)
            cached = self.weight_cache.get(wkey)
            if cached is None:
                cw = weight_c(w, M, self.dyadic)
                if Q(w + 1, M) > self.max_w_over_M:
                    self.max_w_over_M = Q(w + 1, M)
                cq = cw * ((A_VAL - 1) if is_mid else Q(-1, 1))
                clo, chi = frac_interval_96(cq)
                cached = (cq, clo, chi)
                self.weight_cache[wkey] = cached
            cq, clo, chi = cached
            contrib_map[u] = cq
            lo_map[u] = clo
            hi_map[u] = chi
            cur_states.append([u, u, 0])

        middles = [u for u in listed if is_mid_map[u]]
        g_lo = sum(lo_map[u] for u in listed)
        g_hi = sum(hi_map[u] for u in listed)

        case1_group = {}
        case1_age = {}
        unresolved_mids = set(middles)
        if len(listed) > 1 and unresolved_mids:
            for s in range(1, n + 1):
                buckets = {}
                for item in cur_states:
                    c_site = item[1]
                    if c_site & 1:
                        item[2] += 1
                        item[1] = (3 * c_site + 1) >> 1
                    else:
                        item[1] = c_site >> 1
                    st = (item[1], item[2])
                    bkt = buckets.get(st)
                    if bkt is None:
                        buckets[st] = [item[0]]
                    else:
                        bkt.append(item[0])
                for bkt in buckets.values():
                    if len(bkt) <= 1:
                        continue
                    mids_here = [u for u in bkt if u in unresolved_mids]
                    if not mids_here:
                        continue
                    b_hi = sum(hi_map[u] for u in bkt)
                    if b_hi <= 0:
                        failed = True
                    else:
                        b_lo = sum(lo_map[u] for u in bkt)
                        if b_lo > 0:
                            failed = False
                        else:
                            failed = (exact_frac_sum([contrib_map[u] for u in bkt]) <= 0)
                    if failed:
                        grp = tuple(bkt)
                        for v in mids_here:
                            case1_group[v] = grp
                            case1_age[v] = s
                            unresolved_mids.remove(v)
                if not unresolved_mids:
                    break

        case1_nms = {v: tuple(u for u in grp if not is_mid_map[u]) for v, grp in case1_group.items()}
        info = {
            "e": e, "k": k,
            "u_range_len": scan_cnt,
            "listed": tuple(listed),
            "middles": tuple(middles),
            "nonmiddles": tuple(u for u in listed if not is_mid_map[u]),
            "is_mid": is_mid_map,
            "contrib_map": contrib_map,
            "g_lo": g_lo,
            "g_hi": g_hi,
            "g_cell_exact": None,
            "case1_group": case1_group,
            "case1_nms": case1_nms,
            "case1_age": case1_age,
        }
        self.cells[key] = info
        return info

    def cell_g_le(self, cell, thresh: Q) -> bool:
        t_lo, t_hi = frac_interval_96(thresh)
        if cell["g_hi"] <= t_lo:
            return True
        if cell["g_lo"] > t_hi:
            return False
        if cell["g_cell_exact"] is None:
            cm = cell["contrib_map"]
            cell["g_cell_exact"] = exact_frac_sum([cm[u] for u in cell["listed"]])
        return cell["g_cell_exact"] <= thresh


def eval_stay_only(inst: ExactProtocolInstance):
    e, k = 0, 0
    v = T_short(inst.x)
    r = 0
    singletons = 0
    steps = 0
    while True:
        steps += 1
        cell = inst.get_cell(e, k)
        assert v in cell["middles"]
        is_singleton = (len(cell["listed"]) == 1)
        if v in cell["case1_group"]:
            pass
        elif inst.cell_g_le(cell, ETA_VAL * (F_VAL ** e) * (A_VAL ** (-r))):
            pass
        else:
            r += 1
            if is_singleton:
                singletons += 1
        stop, e, k, v = jump_dest(v, e, k, inst.D, inst.R)
        if stop:
            return r, singletons, steps


def solve_w1726_exact(inst: ExactProtocolInstance, target_marks: int = 33, stay_floor: int = 0):
    D, R = inst.D, inst.R
    v0 = T_short(inst.x)
    p_stay = Q(1, 1) / G_VAL  # 500 / 1457
    p_sw = Q(1, 1) - p_stay   # 957 / 1457
    prune_thresh = max(target_marks, stay_floor)

    memo_prob = {}
    memo_max = {}
    memo_choice = {}
    memo_u_val = {}
    memo_nms_agg = {}

    def test_outcome(e, k, v, r):
        cell = inst.get_cell(e, k)
        assert v in cell["middles"]
        if v in cell["case1_nms"]:
            return "fail1", cell["case1_nms"][v]
        if inst.cell_g_le(cell, ETA_VAL * (F_VAL ** e) * (A_VAL ** (-r))):
            return "fail2", cell["nonmiddles"]
        return "mark", ()

    def eval_u_jump(e, k, u, r):
        ukey = (e, k, u, r)
        res = memo_u_val.get(ukey)
        if res is not None:
            return res
        stop_u, ne_u, nk_u, nv_u = jump_dest(u, e, k, D, R)
        if stop_u:
            pr_u = Q(1, 1) if r >= target_marks else Q(0, 1)
            res = (pr_u, r)
        elif r + (D - ne_u) < prune_thresh:
            res = (Q(0, 1), r)
        else:
            res = dp(ne_u, nk_u, nv_u, r)
        memo_u_val[ukey] = res
        return res

    def eval_nms_group(e, k, nms, r):
        gkey = (e, k, id(nms), r)
        res = memo_nms_agg.get(gkey)
        if res is not None:
            return res
        best_pr = Q(0, 1)
        best_pr_u = nms[0] if nms else None
        best_mx = -1
        best_mx_u = None
        for u in nms:
            pr_u, mx_u = eval_u_jump(e, k, u, r)
            if pr_u > best_pr:
                best_pr = pr_u
                best_pr_u = u
            if mx_u > best_mx:
                best_mx = mx_u
                best_mx_u = u
        res = (best_pr, best_pr_u, best_mx, best_mx_u)
        memo_nms_agg[gkey] = res
        return res

    def dp(e, k, v, r):
        key = (e, k, v, r)
        if key in memo_prob:
            return memo_prob[key], memo_max[key]
        outcome, nms = test_outcome(e, k, v, r)
        if outcome == "mark":
            r1 = r + 1
            pr, mx_val = eval_u_jump(e, k, v, r1)
            memo_prob[key] = pr
            memo_max[key] = mx_val
            memo_choice[key] = ("mark", v, r1)
            return pr, mx_val
        else:
            pr_stay, mx_stay = eval_u_jump(e, k, v, r)
            best_pr_sw, _, best_mx_sw, best_u_mx = eval_nms_group(e, k, nms, r)
            if best_mx_sw > mx_stay:
                best_mx = best_mx_sw
                memo_choice[key] = (f"{outcome}-sw", best_u_mx, r)
            else:
                best_mx = mx_stay
                memo_choice[key] = (f"{outcome}-stay", v, r)
            pr = p_stay * pr_stay + p_sw * best_pr_sw
            memo_prob[key] = pr
            memo_max[key] = best_mx
            return pr, best_mx

    opt_prob, max_marks = dp(0, 0, v0, 0)

    # Extract and independently verify witness chain for max_marks:
    witness_chain = []
    ce, ck, cv, cr = 0, 0, v0, 0
    while True:
        act, cu, nr = memo_choice[(ce, ck, cv, cr)]
        stop_c, ne_c, nk_c, nv_c = jump_dest(cu, ce, ck, D, R)
        if stop_c:
            witness_chain.append((f"{act}-stop", ce, ck, cv, cu, nr))
            break
        witness_chain.append((act, ce, ck, cv, cu, nr))
        ce, ck, cv, cr = ne_c, nk_c, nv_c, nr
    assert witness_chain[-1][5] == max_marks

    # 1. Extract and verify a compact rank-independent deterministic switch table u*(e, k, v)
    # on the positive-probability reachable tree from (0, 0, v0, 0):
    table_ri = {}
    visited_ri = {}

    def build_and_verify_ri_table(e, k, v, r):
        tkey = (e, k, v, r)
        if tkey in visited_ri:
            return visited_ri[tkey]
        outcome, nms = test_outcome(e, k, v, r)
        if outcome == "mark":
            r1 = r + 1
            stop_s, ne_s, nk_s, nv_s = jump_dest(v, e, k, D, R)
            val = (Q(1, 1) if r1 >= target_marks else Q(0, 1)) if stop_s else build_and_verify_ri_table(ne_s, nk_s, nv_s, r1)
            visited_ri[tkey] = val
            return val
        else:
            stop_s, ne_s, nk_s, nv_s = jump_dest(v, e, k, D, R)
            val_stay = (Q(1, 1) if r >= target_marks else Q(0, 1)) if stop_s else build_and_verify_ri_table(ne_s, nk_s, nv_s, r)
            best_pr_sw, _, _, _ = eval_nms_group(e, k, nms, r)
            if best_pr_sw == 0:
                val = p_stay * val_stay
                visited_ri[tkey] = val
                return val
            ekv = (e, k, v)
            if ekv not in table_ri:
                chosen_u = next(u for u in nms if eval_u_jump(e, k, u, r)[0] == best_pr_sw)
                table_ri[ekv] = chosen_u
            u_star = table_ri[ekv]
            assert u_star in nms
            stop_u, ne_u, nk_u, nv_u = jump_dest(u_star, e, k, D, R)
            val_sw = (Q(1, 1) if r >= target_marks else Q(0, 1)) if stop_u else build_and_verify_ri_table(ne_u, nk_u, nv_u, r)
            val = p_stay * val_stay + p_sw * val_sw
            visited_ri[tkey] = val
            return val

    ri_prob = build_and_verify_ri_table(0, 0, v0, 0)
    assert ri_prob == opt_prob, f"Rank-independent mismatch: {ri_prob} != {opt_prob}"

    # 2. Check cell-injectivity collisions and build priority-weighted cell-injective table:
    by_cell = {}
    for (e, k, v), u in table_ri.items():
        by_cell.setdefault((e, k), []).append((v, u))
    collision_cells = {ck: pairs for ck, pairs in by_cell.items() if len({u for _, u in pairs}) < len(pairs)}

    reach_w = {(0, 0, v0, 0): Q(1, 1)}
    for (e, k, v, r) in sorted(visited_ri.keys(), key=lambda x: x[0]):
        w = reach_w.get((e, k, v, r), Q(0, 1))
        if w == 0:
            continue
        outcome, _ = test_outcome(e, k, v, r)
        if outcome == "mark":
            st_s, ne_s, nk_s, nv_s = jump_dest(v, e, k, D, R)
            if not st_s:
                reach_w[(ne_s, nk_s, nv_s, r + 1)] = reach_w.get((ne_s, nk_s, nv_s, r + 1), Q(0, 1)) + w
        else:
            st_s, ne_s, nk_s, nv_s = jump_dest(v, e, k, D, R)
            if not st_s:
                reach_w[(ne_s, nk_s, nv_s, r)] = reach_w.get((ne_s, nk_s, nv_s, r), Q(0, 1)) + w * p_stay
            if (e, k, v) in table_ri:
                st_u, ne_u, nk_u, nv_u = jump_dest(table_ri[(e, k, v)], e, k, D, R)
                if not st_u:
                    reach_w[(ne_u, nk_u, nv_u, r)] = reach_w.get((ne_u, nk_u, nv_u, r), Q(0, 1)) + w * p_sw

    ekv_weight = {}
    ekv_ranks = {}
    for (e, k, v, r), w in reach_w.items():
        if w > 0 and test_outcome(e, k, v, r)[0] != "mark":
            ekv_weight[(e, k, v)] = ekv_weight.get((e, k, v), Q(0, 1)) + w
            ekv_ranks.setdefault((e, k, v), []).append((w, r))

    table_inj = {}
    used_nms_in_cell = {}
    for (e, k, v) in sorted(ekv_weight, key=lambda x: (-ekv_weight[x], x)):
        _, nms = test_outcome(e, k, v, ekv_ranks[(e, k, v)][0][1])
        used = used_nms_in_cell.setdefault((e, k), set())
        best_u, best_sc = None, Q(0, 1)
        for u in nms:
            if u in used:
                continue
            sc = sum(w * eval_u_jump(e, k, u, r)[0] for w, r in ekv_ranks[(e, k, v)])
            if sc > best_sc:
                best_sc = sc
                best_u = u
        if best_u is not None:
            table_inj[(e, k, v)] = best_u
            used.add(best_u)

    # Verify strict cell-injectivity of table_inj:
    inj_by_cell = {}
    for (e, k, v), u in table_inj.items():
        s = inj_by_cell.setdefault((e, k), set())
        assert u not in s, f"Duplicate nonmiddle {u} in cell {(e, k)}"
        s.add(u)

    visited_inj = {}

    def eval_inj_table(e, k, v, r):
        tkey = (e, k, v, r)
        if tkey in visited_inj:
            return visited_inj[tkey]
        outcome, _ = test_outcome(e, k, v, r)
        if outcome == "mark":
            st_s, ne_s, nk_s, nv_s = jump_dest(v, e, k, D, R)
            val = (Q(1, 1) if r + 1 >= target_marks else Q(0, 1)) if st_s else eval_inj_table(ne_s, nk_s, nv_s, r + 1)
        else:
            st_s, ne_s, nk_s, nv_s = jump_dest(v, e, k, D, R)
            vs = (Q(1, 1) if r >= target_marks else Q(0, 1)) if st_s else eval_inj_table(ne_s, nk_s, nv_s, r)
            u_star = table_inj.get((e, k, v))
            if u_star is None:
                val = p_stay * vs
            else:
                st_u, ne_u, nk_u, nv_u = jump_dest(u_star, e, k, D, R)
                vsw = (Q(1, 1) if r >= target_marks else Q(0, 1)) if st_u else eval_inj_table(ne_u, nk_u, nv_u, r)
                val = p_stay * vs + p_sw * vsw
        visited_inj[tkey] = val
        return val

    ri_inj_prob = eval_inj_table(0, 0, v0, 0)

    return {
        "opt_prob": opt_prob,
        "ri_prob": ri_prob,
        "ri_table_size": len(table_ri),
        "collision_cells": collision_cells,
        "ri_inj_prob": ri_inj_prob,
        "inj_table_size": len(table_inj),
        "built_cells": len(inst.cells),
        "reachable_states": len(memo_prob),
        "max_marks": max_marks,
        "witness_chain": witness_chain,
    }


def verify_witness_chain_independently(inst: ExactProtocolInstance, chain):
    """Step-by-step independent replay & verification of an extracted witness chain."""
    ce, ck, cv, cr = 0, 0, T_short(inst.x), 0
    for idx, (act, e, k, v, u, r_after) in enumerate(chain):
        assert (e, k, v) == (ce, ck, cv), f"Step {idx} state mismatch"
        cell = inst.get_cell(e, k)
        assert v in cell["middles"], f"Step {idx} incoming {v} not a middle"
        is_fail1 = v in cell["case1_nms"]
        is_fail2 = (not is_fail1) and inst.cell_g_le(cell, ETA_VAL * (F_VAL ** e) * (A_VAL ** (-cr)))
        if act.startswith("mark"):
            assert not is_fail1 and not is_fail2
            assert u == v and r_after == cr + 1
        elif "-stay" in act:
            assert is_fail1 or is_fail2
            assert u == v and r_after == cr
        elif "-sw" in act:
            assert is_fail1 or is_fail2
            nms = cell["case1_nms"][v] if is_fail1 else cell["nonmiddles"]
            assert u in nms and r_after == cr
        else:
            raise AssertionError(f"Unknown action {act}")
        stop_c, ne_c, nk_c, nv_c = jump_dest(u, e, k, inst.D, inst.R)
        if idx == len(chain) - 1:
            assert stop_c and act.endswith("-stop")
        else:
            assert not stop_c
            ce, ck, cv, cr = ne_c, nk_c, nv_c, r_after


def main():
    t0 = time.perf_counter()
    print("=== WAVE-9 EXACT VERIFICATION SUITE ===", flush=True)

    # ------------------------------------------------------------------
    # 1. Task A.2: Continued-Fraction Convergents, Farey Dichotomy & Row B
    # ------------------------------------------------------------------
    print("\n[1/4] Verifying Continued-Fraction Convergents, Farey Dichotomy & Row B Thresholds...", flush=True)
    assert P_A * Q_22 - P_22 * Q_A == 1, "Bracket A Farey determinant must equal +1"
    assert P_B == P_A + P_22 and Q_B == Q_A + Q_22, "Row B must be exact mediant of Row A and Conv[22]"

    cf, convs = cf_convergents_log2_3()
    assert cf[:26] == [1, 1, 1, 2, 2, 3, 1, 5, 2, 23, 2, 2, 1, 1, 55, 1, 4, 3, 1, 1, 15, 1, 9, 2, 5, 7]
    assert (convs[22][6], convs[22][7]) == (P_22, Q_22)
    assert (convs[23][6], convs[23][7]) == (P_B, Q_B)

    # Semi[25, m=1/7]: first positive-slack Diophantine row above Row B
    P_S25_1, Q_S25_1 = convs[23][6] + convs[24][6], convs[23][7] + convs[24][7]
    assert (P_S25_1, Q_S25_1) == (1411629234715, 890638885193)
    delta_B_hi = P_B * LEAN_LN2_HI - Q_B * LEAN_LN3_LO
    d_grid_B_lo = LEAN_LN2_LO / Q_B
    assert 0 < delta_B_hi < d_grid_B_lo  # Row B satisfies WindowPath.lean tiny (delta/d = 0.1783 < 1)

    delta_S25_lo = P_S25_1 * LEAN_LN2_LO - Q_S25_1 * LEAN_LN3_HI
    d_grid_S25_hi = LEAN_LN2_HI / Q_S25_1
    assert delta_S25_lo > d_grid_S25_hi  # Semi[25, 1/7] violates delta < d (delta/d = 1.0018 > 1)!

    # Row B exact threshold checks: reproduce CyclesWhole.lean 25529 at (N=44, S=576, d=0)
    # and certify new 25476 at (N=43, S=576, d=1) and 25468 at (N=43, S=1152, CUT=20, d=1)!
    rb_44_25528, _, _, _, _ = eval_window_ceilings(P_B, Q_B, 44, 25528, 576, 360, 18, 4608)
    rb_44_25529, _, _, _, _ = eval_window_ceilings(P_B, Q_B, 44, 25529, 576, 360, 18, 4608)
    assert not rb_44_25528["disc_d0"][3] and rb_44_25529["disc_d0"][3]

    rb_43_576, wr_b43, _, _, sing_b43 = eval_window_ceilings(P_B, Q_B, 43, 25476, 576, 360, 18, 4608)
    assert rb_43_576["disc_d1"][3] and not rb_43_576["disc_d0"][3]
    rb_43_1152, _, _, _, _ = eval_window_ceilings(P_B, Q_B, 43, 25468, 1152, 720, 20, 8 * 1152)
    assert rb_43_1152["disc_d1"][3] and not rb_43_1152["disc_d0"][3]
    print(f"  Row B (P_B={P_B}, Q_B={Q_B}): CyclesWhole.lean N=44 d0 passes at 25529 (fails 25528).", flush=True)
    print(f"  Row B NEW d=1 N=43 (w/2^f={float(wr_b43):.3f}, sing={sing_b43}/44): S=576 passes at 25476; S=1152 CUT=20 passes at 25468 (-61*2^60)!", flush=True)

    # ------------------------------------------------------------------
    # 2. Task A.1: Row A Horizon Sweep & Continuous-vs-Discrete Divergence
    # ------------------------------------------------------------------
    print("\n[2/4] Verifying Row A Horizon Sweep, Phase Transition (N=41->43) & S=1152 Record (2152)...", flush=True)
    row_a_unclipped = {}
    for N_val in (38, 40, 41, 42, 43, 44, 53):
        top_sc = (N_val * 576) // 4
        cut_sc = max(18, min_cut_for_top(576, top_sc))
        res_a, wr_a, mtd_a, mt1_a, sc_a = eval_window_ceilings(P_A, Q_A, N_val, 2075, 576, 360, cut_sc, top_sc)
        row_a_unclipped[N_val] = (res_a, wr_a, mtd_a, mt1_a, sc_a)
        print(
            f"  Row A N={N_val:2d} (top={top_sc:4d}, CUT={cut_sc:2d}): w/2^f={float(wr_a):6.3f} | "
            f"dens_d1={float(res_a['dens_d1'][0]):8.3f} | disc_d1={float(res_a['disc_d1'][0]):8.3f} "
            f"(disc_d0={float(res_a['disc_d0'][0]):8.3f})",
            flush=True,
        )

    # Phase transition assertions at N = 41 -> 42 -> 43 -> 53:
    assert row_a_unclipped[41][1] > 1 > row_a_unclipped[42][1]  # 2^(f+1) crosses cell width between N=41 and N=42!
    assert row_a_unclipped[42][0]["dens_d1"][0] > 2075 > row_a_unclipped[43][0]["dens_d1"][0]  # dens_d1 < 2075 at N=43!
    assert row_a_unclipped[53][0]["dens_d1"][0] < 1863  # drops below 1863*2^60 at N=53!
    # Unique discrete minimum at N = 41 & monotonic discrete climb for N >= 41:
    d1_seq = [row_a_unclipped[n][0]["disc_d1"][0] for n in (38, 40, 41, 42, 43, 44, 53)]
    assert d1_seq[0] > d1_seq[1] > d1_seq[2]
    assert d1_seq[2] < d1_seq[3] < d1_seq[4] < d1_seq[5] < d1_seq[6]

    # Asymptotic discrete climb to W19 grid ceiling (2726.985*2^60) at N = 84, 118 (fixed CUT=18 is exact since t < 4608):
    r84, _, _, mt84, _ = eval_window_ceilings(P_A, Q_A, 84, 2075, 576, 360, 18, 4608)
    r118, _, _, mt118, _ = eval_window_ceilings(P_A, Q_A, 118, 2075, 576, 360, 18, 4608)
    assert mt84 < 4608 and mt118 < 4608
    assert d1_seq[6] < r84["disc_d1"][0] < r118["disc_d1"][0] < 2727
    print(f"  Row A discrete asymptotic climb: N=84 -> {float(r84['disc_d1'][0]):.3f}, N=118 -> {float(r118['disc_d1'][0]):.3f} (-> 2726.985)", flush=True)

    # New sound discrete record on Row A at S = 1152, tip = 720, N = 41, CUT = 20, top = 9216: 2152 passes!
    ra_2151, _, _, _, _ = eval_window_ceilings(P_A, Q_A, 41, 2151, 1152, 720, 20, 8 * 1152)
    ra_2152, _, _, _, _ = eval_window_ceilings(P_A, Q_A, 41, 2152, 1152, 720, 20, 8 * 1152)
    assert not ra_2151["disc_d1"][3] and ra_2152["disc_d1"][3]
    print("  Row A NEW S=1152 CUT=20 d=1 record certified: level=2151 fails, level=2152 PASSES (down 7*2^60 from 2159)!", flush=True)

    # ------------------------------------------------------------------
    # 3. Task B Control: W1713 §5 Control x = 4750523903, b = 32, H = 312
    # ------------------------------------------------------------------
    print("\n[3/4] Verifying W1713 §5 Control (x = 4750523903, b = 32, H = 312, D = 156)...", flush=True)
    inst_ctrl = ExactProtocolInstance(4750523903, 32, 312, 156, dyadic=True)
    ctrl_r, ctrl_sing, ctrl_steps = eval_stay_only(inst_ctrl)
    assert inst_ctrl.first_drop == 313 and ctrl_r == 63 and ctrl_sing == 24 and ctrl_steps == 104
    print(f"  Control verified: first_drop={inst_ctrl.first_drop}, marks={ctrl_r}, singletons={ctrl_sing}, steps={ctrl_steps}", flush=True)

    # ------------------------------------------------------------------
    # 4. Task B Main: W1726 (#13116 on N4377) x = 7733014687, H = 112 vs 120
    # ------------------------------------------------------------------
    print("\n[4/4] Verifying W1726 (#13116) Exact Rational Certificates & Witness Chains...", flush=True)
    inst_112 = ExactProtocolInstance(7733014687, 32, 112, 56, dyadic=True)
    assert inst_112.first_drop == 188 and inst_112.y == 301968867439 and inst_112.K == 74
    sr_112, ss_112, st_112 = eval_stay_only(inst_112)
    assert (sr_112, ss_112, st_112) == (30, 18, 39)
    res_112 = solve_w1726_exact(inst_112, target_marks=33, stay_floor=sr_112)
    verify_witness_chain_independently(inst_112, res_112["witness_chain"])

    expected_p112 = Q(1755739899309483549, 1457 ** 6)
    assert res_112["max_marks"] == 33
    assert res_112["opt_prob"] == expected_p112 == res_112["ri_prob"] == res_112["ri_inj_prob"]
    assert len(res_112["collision_cells"]) == 0 and res_112["ri_table_size"] == 9
    assert Q(183, 1000) < res_112["opt_prob"] < Q(197, 1000)
    sw_112 = [s for s in res_112["witness_chain"] if "-sw" in s[0]]
    assert len(sw_112) == 2
    print(
        f"  H=112 (D=56): stay_only=30, max_marks={res_112['max_marks']} (39 steps, 2 switches), "
        f"exact Pr(marks>=33) = {res_112['opt_prob']} ≈ {float(res_112['opt_prob']):.8f} in (0.183, 0.197) "
        f"[9-entry rank-independent & cell-injective table, 0 collisions]",
        flush=True,
    )

    inst_120 = ExactProtocolInstance(7733014687, 32, 120, 60, dyadic=True)
    assert inst_120.first_drop == 188 and inst_120.y == 859903532671 and inst_120.K == 80
    sr_120, ss_120, st_120 = eval_stay_only(inst_120)
    assert (sr_120, ss_120, st_120) == (32, 19, 42)
    res_120 = solve_w1726_exact(inst_120, target_marks=33, stay_floor=sr_120)
    verify_witness_chain_independently(inst_120, res_120["witness_chain"])

    expected_p120 = Q(31198134700590284261186486889249, 1457 ** 10)
    expected_p120_inj = Q(30974234779839303524768586639249, 1457 ** 10)
    assert res_120["max_marks"] == 36
    assert res_120["opt_prob"] == expected_p120 == res_120["ri_prob"]
    assert res_120["ri_table_size"] == 30 and len(res_120["collision_cells"]) == 2
    assert res_120["ri_inj_prob"] == expected_p120_inj and res_120["ri_inj_prob"] > Q(70, 100)
    assert res_120["opt_prob"] > Q(723, 1000)
    sw_120 = [s for s in res_120["witness_chain"] if "-sw" in s[0]]
    assert len(sw_120) == 3
    print(
        f"  H=120 (D=60): stay_only=32, max_marks={res_120['max_marks']} (43 steps, 3 switches), "
        f"exact Pr(marks>=33) = {res_120['opt_prob']} ≈ {float(res_120['opt_prob']):.8f} > 0.723 "
        f"[30-entry rank-independent table; 29-entry cell-injective = {float(res_120['ri_inj_prob']):.8f} > 0.70]",
        flush=True,
    )

    print(f"\nALL WAVE-9 EXACT ASSERTIONS PASSED in {time.perf_counter() - t0:.2f}s (EXIT 0).", flush=True)


if __name__ == "__main__":
    main()
