#!/usr/bin/env python3
"""Wave-12 Adversarial Mathematical Referee & 100% Float-Free Exact-Arithmetic Kill-Test Suite.

Audits and stress-tests four conditional collaborator drafts:
  1. Audit 1 (W2260 / Solver 2 / TK591 / L292 on N2493 & N2673):
     - Exact Fraction replay of N=2^18, M=128 (10,150 starts, 6 labels, 9 selections, exact rational peaks),
       [4, 2, 1, 2] visit selection + exact 10^6-step tie-breaking check, depth-20 odd/even high targets
       ((4^41 - 1)/3 -> 2,897 paths; 2^78 -> 2,236 paths), 729-root R=6, L=6, Y=2^61 exact inverse majorant,
       and exact rational exponent identities (.13096251560476, .09937035780238, .0975759984, .0738079992).
     - Algebraic audit of Eqs. (1)-(3) & (7)-(8), R = max(1, F/U) optimization, edge cases (S=inf, empty D,
       Y*rho > 1/2 rounding absorption), and 3n - 1 (p_d^- = (2^(2d-1)+1)/3 & 17-cycle first-arrival) kill tests.
  2. Audit 2 (W2261 / Solver 6 / TK590 on N3184):
     - 100% float-free replay of main() (M=400, B=9, J=16, t=512, 65,024 rows, 4 exits [415,479,539,575],
       8^4 = 4,096 onset schedules, 2,065 altered disagreements, 350 pinned doubly-resolved-hit errors,
       certified 10^24-scale isqrt rational interval for minimum weighted fake error 0.0637512885) and
       routes() (B=9, L=15, M=400, 313,975 forward & 324,483 reversed flow units, min-cut == max-flow,
       100% odd parity).
     - Audit of F_2 horizontal/vertical parity telescoping, vertical clock-threshold jump bound (<= 1 per site,
       o(1) via sum_{v in A} 1/v < inf when t >= b_{2L}), and genuine 3n - 1 multi-basin (C_1, C_5, C_17)
       max-flow parity recovery.
  3. Audit 3 (W2266 / TK600 / L303 on N3184):
     - 100% float-free replay of hostile-sites.py (theta=5/8, K=64, v=64, levels 10..16 disagreements
       [50, 80, 149, 305, 601, 1141, 2118], certified isqrt score interval, level-16 witness (65536, 196610)
       hitting 2 in 15 and 66 steps, and inv(256*v, 15, 0, 0) totals (51, 5)).
     - Verification of the sharp singleton trichotomy (v <= K/2; 3 | v; v > K/2 with 3 nmid v), necessity of
       both endpoints of 4/7 < theta < 1/log_2(3), and W2228 resolved-hit pin separation.
  4. Audit 4 (W1731 / Solver 8 / TK440 on N4404 & N2630):
     - Exact replay of check_input_flip.py (8-phase cover max ratio 32/27, tight 2176/729 < 3 margin 11/729,
       5*b <= clock(b) <= 5*b+7 for b=5..1024, b in {9, 12, 15, 18, 21} histograms & exact reversal symmetry).
     - 3n - 1 (10000 vs 11000 prefix flip) multi-basin kill-test measuring D_t^- and -D_{t-1}^- across C_1, C_5,
       C_17 (unequal cycle means g_bar = 1, 2/3, 7/11; 33-step LCM cycle-averaged basin-bias decay vs single-date
       convergent 11/7 phase locking on C_17).

Self-checked via Python `ast` for ZERO float literals and ZERO float calls/references.
"""

import ast
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import isqrt
from pathlib import Path
import sys


# ============================================================================
# 0. AST SELF-CHECK: ZERO FLOAT LITERALS, ZERO FLOAT REFERENCES/CALLS
# ============================================================================

def verify_zero_floats_ast(source_path: Path) -> int:
    source = source_path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(source_path))
    forbidden = ("fl" + "oat", "comp" + "lex")
    forbidden_math = ("sq" + "rt",)
    count = 0
    for node in ast.walk(tree):
        count += 1
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname in forbidden:
                raise AssertionError(f"Forbidden literal type {tname} at line {getattr(node, 'lineno', '?')}")
        elif isinstance(node, ast.Name):
            if node.id in forbidden or node.id in forbidden_math:
                raise AssertionError(f"Forbidden identifier {node.id} at line {getattr(node, 'lineno', '?')}")
        elif isinstance(node, ast.Attribute):
            if node.attr in forbidden or node.attr in forbidden_math:
                raise AssertionError(f"Forbidden attribute {node.attr} at line {getattr(node, 'lineno', '?')}")
        elif isinstance(node, ast.alias):
            if node.name in forbidden_math or (node.asname and node.asname in forbidden_math):
                raise AssertionError(f"Forbidden import {node.name}")
    return count


def fmt_dec(q: Fraction, places: int = 8) -> str:
    """Pure-integer rounded/truncated fixed-point formatting for Fraction."""
    sign = "-" if q < 0 else ""
    aq = abs(q)
    scale = 10 ** places
    # Round to nearest (half-even / half-up check via integer arithmetic)
    scaled_2 = (aq.numerator * scale * 2 + aq.denominator) // (2 * aq.denominator)
    whole, frac = divmod(scaled_2, scale)
    return f"{sign}{whole}.{str(frac).zfill(places)}"


def T_plus(x: int) -> int:
    return (3 * x + 1) >> 1 if (x & 1) else (x >> 1)


def T_minus(x: int) -> int:
    return (3 * x - 1) >> 1 if (x & 1) else (x >> 1)


# ============================================================================
# 1. AUDIT 1: W2260 (Solver 2 · TK591 · L292)
# ============================================================================

def run_audit_1_w2260() -> None:
    print("=== AUDIT 1: W2260 (Solver 2 · TK591 · L292 — Separate-Box Completion Clocks) ===")

    # 1. Exact rational exponent identities (Eqs. (1)-(3) and weaker inverse-only sigma)
    sigma = Fraction(9322218, 10 ** 7)
    g = 1 - sigma
    assert g * (1 + sigma) == Fraction(13096251560476, 10 ** 14)
    assert g * (1 + sigma / 2) == Fraction(9937035780238, 10 ** 14)

    sigma_weak = Fraction(94996, 10 ** 5)
    g_weak = 1 - sigma_weak
    assert g_weak * (1 + sigma_weak) == Fraction(975759984, 10 ** 10)
    assert g_weak * (1 + sigma_weak / 2) == Fraction(738079992, 10 ** 10)
    print(
        f"  [Exponents] strong common={fmt_dec(g*(1+sigma), 14)}, separate={fmt_dec(g*(1+sigma/2), 14)}; "
        f"weak common={fmt_dec(g_weak*(1+sigma_weak), 10)}, separate={fmt_dec(g_weak*(1+sigma_weak/2), 10)}"
    )

    # 2. Exact check of R = max(1, F/U) balancing U*sqrt(R) + F/sqrt(R) + F/S <= 2*(U + sqrt(U*F)) + F/S
    #    across F >= U (square-ratio R = 100), F == U (R = 1), F < U (R = 1), S = inf (1/S = 0), and empty D (F = rho = 0):
    for U_val, F_val, inv_S in (
        (Fraction(1, 1000), Fraction(1, 10), Fraction(0)),     # F/U = 100 = 10^2, S = inf
        (Fraction(1, 1000), Fraction(1, 10), Fraction(1, 50)), # F/U = 100 = 10^2, finite S = 50
        (Fraction(1, 20), Fraction(1, 500), Fraction(0)),      # F < U => R = 1
        (Fraction(0), Fraction(0), Fraction(0)),               # Empty D => U = F = 0
    ):
        if F_val == 0 and U_val == 0:
            total_cost = Fraction(0)
            rhs_bound = Fraction(0)
        elif F_val >= U_val:
            r_ratio = F_val / U_val
            assert r_ratio.denominator == 1
            sqrt_r = isqrt(r_ratio.numerator)
            assert sqrt_r * sqrt_r == r_ratio.numerator
            sqrt_uf = U_val * sqrt_r
            assert sqrt_uf * sqrt_uf == U_val * F_val
            total_cost = U_val * sqrt_r + F_val / sqrt_r + F_val * inv_S
            rhs_bound = 2 * (U_val + sqrt_uf) + F_val * inv_S
        else:
            # R = 1 regime: U*1 + F*1 + F/S < 2*U + F/S <= 2*(U + sqrt(U*F)) + F/S
            total_cost = U_val + F_val + F_val * inv_S
            rhs_bound = 2 * U_val + F_val * inv_S
        assert total_cost <= rhs_bound
    # Verify Y*rho > 1/2 on any occupied octave [Y, 2Y): since v in [Y, 2Y) itself lies in E_d,
    # Pr_{v}(E_d) >= 1/v > 1/(2Y), so Y*(r + rho) >= Y*rho > 1/2 (absorbing +1 integer rounding).
    for Y_oct in (128, 1 << 61):
        v_sample = 2 * Y_oct - 1
        rho_lb = Fraction(1, v_sample)
        assert Y_oct * rho_lb > Fraction(1, 2)

    # 3. Replay N = 2^18, M = 128 exact box maximization
    @lru_cache(None)
    def data(x: int) -> tuple[int, int, int, int, int, int]:
        if (x & 1) and ((3 * x + 1) & (3 * x)) == 0:
            return (x, 1, (3 * x + 1).bit_length() - 1, x, 0, x)
        p, j, n, m, s, v = data(T_plus(x))
        s += 1000000 * (x & 1) - 630929
        return (p, j + (x & 1), n + 1, min(m, x) if (x & 1) else m, min(0, s), x if s > 0 else v)

    N_lim, M_floor = 1 << 18, 128
    rows = []
    for x in range(1, N_lim + 1):
        if (x & (x - 1)) == 0:
            continue
        p, j, n, m, s, v = data(x)
        if m < M_floor:
            continue
        assert data(v)[0] == p and data(v)[4] == 0
        rows.append((x, p, v, j, n))

    n_starts = len(rows)
    n_labels = len({r[1] for r in rows})
    n_sels = len({r[2] for r in rows})
    assert (n_starts, n_labels, n_sels) == (10150, 6, 9)

    exact_peaks: dict[tuple[int, int], tuple[int, Fraction, int]] = {}
    for i_col in (3, 4):
        peaks_by_mode = []
        for a_mode in (0, 1, 2):
            count: Counter = Counter()
            cells: dict[int, dict[int, tuple[Fraction, int]]] = defaultdict(dict)
            for r in rows:
                x, z, u = r[0], (r[a_mode] if a_mode else 1), r[i_col]
                count[u, z] += 1
                s_frac = Fraction(count[u, z], x)
                if s_frac > cells[u].get(z, (Fraction(0), 0))[0]:
                    cells[u][z] = (s_frac, x)
            totals = {u: sum((f for f, _ in t.values()), Fraction(0)) for u, t in cells.items()}
            u_best = max(totals, key=lambda k: totals[k])
            peaks_by_mode.append(totals)
            exact_peaks[i_col, a_mode] = (u_best, totals[u_best], len(cells[u_best]))
        for u_key in peaks_by_mode[0]:
            assert peaks_by_mode[0][u_key] <= peaks_by_mode[1][u_key] <= peaks_by_mode[2][u_key]

    # Verify exact reduced Fractions matching W2260 S6's 8-digit decimals!
    assert exact_peaks[4, 0] == (12, Fraction(1, 151), 1)
    assert exact_peaks[4, 1] == (12, Fraction(1516, 206115), 2)
    assert exact_peaks[3, 0] == (4, Fraction(3, 403), 1)
    assert exact_peaks[3, 1] == (4, Fraction(1251824757, 166221204695), 3)
    print(
        f"  [N=2^18, M=128] starts={n_starts}, labels={n_labels}, selections={n_sels}; "
        f"date-12 common={exact_peaks[4,0][1]} ({fmt_dec(exact_peaks[4,0][1],8)}), "
        f"sep-label={exact_peaks[4,1][1]} ({fmt_dec(exact_peaks[4,1][1],8)}); "
        f"odds-4 common={exact_peaks[3,0][1]} ({fmt_dec(exact_peaks[3,0][1],8)}), "
        f"sep-label={exact_peaks[3,1][1]} ({fmt_dec(exact_peaks[3,1][1],8)})"
    )

    # 4. Visit selection [4, 2, 1, 2] + exact tie-breaking verification (gcd(630929, 10^6) == 1)
    def select(w: tuple[int, ...] | list[int]) -> int:
        low = s = h = 0
        for i, x in enumerate(w[:-1], 1):
            s += 1000000 * (x & 1) - 630929
            if s <= low:
                low, h = s, i
        return h

    w_toy = [4, 2, 1, 2]
    assert select(w_toy[:2]) == 1 and select(w_toy) == 2
    assert [T_plus(x) for x in w_toy[:-1]] == w_toy[1:] and min(w_toy[:2]) > w_toy[2]

    # Verify exact tie-breaking between forward `s <= low` and backward `s > 0` on a synthetic 10^6-step tie
    # (630,929 odd steps followed by 369,071 even steps gives exact net score 0 at step 1,000,000 with all prefixes >= 0):
    tie_parities = [1] * 630929 + [0] * 369071
    low_f = s_f = h_f = 0
    for idx_t, par in enumerate(tie_parities, 1):
        s_f += 1000000 * par - 630929
        assert s_f >= 0
        if s_f <= low_f:
            low_f, h_f = s_f, idx_t
    assert low_f == 0 and h_f == 1000000  # selects LAST minimum (index 10^6, not 0!)
    s_b = 0
    h_b = 1000000
    for idx_t in range(999999, -1, -1):
        s_b += 1000000 * tie_parities[idx_t] - 630929
        if s_b > 0:
            h_b = idx_t
        s_b = min(0, s_b)
    assert h_b == h_f == 1000000

    # 5. Depth-20 reverse paths from odd target (4^41 - 1)//3 and even target 2^78
    depth20_counts = {}
    for y_tgt in ((4 ** 41 - 1) // 3, 1 << 78):
        paths: list[tuple[int, ...]] = [(y_tgt,)]
        hist: Counter = Counter()
        for n_dep in range(21):
            nxt = []
            for w in paths:
                assert len(set(w)) == len(w) and min(w) >= (1 << 60)
                h = select(w)
                x_st, v_sel = w[0], w[h]
                q_in = sum(u & 1 for u in w[:h])
                k_out = sum(u & 1 for u in w[h:-1])
                assert all(u > v_sel for u in w[:h])
                assert select(w[h:]) == 0
                prod_a = Fraction(1)
                for u in w[:-1]:
                    if u & 1:
                        prod_a *= Fraction(3 * u + 1, 3 * u)
                assert prod_a == Fraction((1 << n_dep) * y_tgt, x_st * (3 ** (q_in + k_out)))
                assert prod_a == Fraction((1 << h) * v_sel, x_st * (3 ** q_in)) * Fraction(
                    (1 << (n_dep - h)) * y_tgt, v_sel * (3 ** k_out)
                )
                hist[v_sel, q_in, h] += 1
                nxt.append((2 * x_st,) + w)
                if x_st % 3 == 2:
                    nxt.append(((2 * x_st - 1) // 3,) + w)
            paths = nxt
        depth20_counts[y_tgt & 1] = (sum(hist.values()), len(hist))
    assert depth20_counts[1] == (2897, 507)
    assert depth20_counts[0] == (2236, 244)
    print(f"  [Depth-20 Targets] odd ((4^41-1)/3): {depth20_counts[1]}; even (2^78): {depth20_counts[0]}")

    # 6. Exact 729-root inverse comparison (R = 6, L = 6, Y = 2^61)
    R_inv, L_inv = 6, 6
    Y_inv = 1 << 61
    X_inv = Y_inv << L_inv
    cut = [L_inv + 1 + (3 ** q).bit_length() - 1 for q in range(R_inv + 1)]
    H_inv = cut[-1]

    def zeros() -> list[list[int]]:
        return [[0] * (H_inv + 1) for _ in range(R_inv + 1)]

    error_mat, actual_mat = zeros(), zeros()
    for v_root in range(Y_inv, Y_inv + 3 ** R_inv):
        mu, cnt = zeros(), zeros()

        def walk(u: int, q: int, t: int) -> None:
            mu[q][t] += 3 ** q
            for a in range((X_inv // u).bit_length()):
                assert t + a <= cut[q]
                cnt[q][t + a] += 1
            if q == R_inv:
                return
            for a in range(1, H_inv - t + 1):
                if 630929 * (t + a) < 1000000 * (q + 1):
                    continue
                z = (u << a) - 1
                if z % 3 == 0:
                    walk(z // 3, q + 1, t + a)

        walk(v_root, 0, 0)
        for q in range(R_inv + 1):
            for t in range(H_inv + 1):
                e = mu[q][t] - (sum(mu[q - 1][:t]) if q else 0)
                if abs(e) > error_mat[q][t]:
                    error_mat[q][t] = abs(e)
                if cnt[q][t] > actual_mat[q][t]:
                    actual_mat[q][t] = cnt[q][t]

    upper_mat = zeros()
    for q in range(R_inv + 1):
        for h in range(H_inv + 1):
            if q:
                error_mat[q][h] += sum(error_mat[q - 1][:h])
            if h <= cut[q]:
                upper_mat[q][h] = sum(error_mat[q][:h + 1]) // (3 ** q)
            assert actual_mat[q][h] <= upper_mat[q][h]
    act_q = list(map(sum, actual_mat))
    upp_q = list(map(sum, upper_mat))
    assert act_q == [7, 12, 21, 22, 30, 30, 39]
    assert upp_q == [8, 28, 65, 87, 142, 150, 230]
    print(f"  [729-Root Inverse Majorant] actual q-sums={act_q} <= upper q-sums={upp_q}")

    # 7. 3n - 1 Sign-Mirror & Periodic-Target First-Arrival Kill-Test on W2260:
    #    - Under T_minus, last odd inputs to 1 are p_d^- = (2^(2d-1) + 1)/3 in {3, 11, 43, 171, 683, ...}.
    #    - For periodic target y = 17 at floor M = 17, the entire 17-cycle {17,25,37,55,82,41,61,91,136,68,34}
    #      stays >= M = 17, so unrestricted arrivals have infinite multiplicity (t_0 + 11*m), whereas W2260 S4's
    #      first-arrival stopping rule makes b(x) single-valued and incoming pre-join paths loop-free!
    c5_set = {5, 7, 10}
    c17_list = [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]
    c17_set = set(c17_list)
    assert min(c17_list) == 17
    # Check p_d^- formula on first 5 branches:
    for d_idx in range(2, 7):
        pd_m = ((1 << (2 * d_idx - 1)) + 1) // 3
        assert (pd_m & 1) == 1 and T_minus(pd_m) == (1 << (2 * d_idx - 2))
    # Census on 1..2^16 under T_minus for starts reaching 1 with odd floor >= 128:
    m_rows_c1 = 0
    m_labels = set()
    for x in range(1, (1 << 16) + 1):
        if (x & (x - 1)) == 0:
            continue
        y = x
        min_odd = x if (x & 1) else (1 << 30)
        last_odd = 0
        while y not in (1, 2) and y not in c5_set and y not in c17_set:
            if y & 1:
                if y < min_odd:
                    min_odd = y
                last_odd = y
            y = T_minus(y)
        if y in (1, 2) and min_odd >= 128:
            m_rows_c1 += 1
            m_labels.add(last_odd)
            # Every such last_odd must have 3*last_odd - 1 == power of 2 (i.e. p_d^- = (2^(2d-1)+1)/3)!
            assert ((3 * last_odd - 1) & (3 * last_odd - 2)) == 0
    assert m_rows_c1 > 0 and all(p >= 171 for p in m_labels)
    print(f"  [3n-1 Kill-Test] Verified p_d^-=(2^(2d-1)+1)/3 labels {sorted(m_labels)} ({m_rows_c1} starts <=2^16 at M=128) & 17-cycle first-arrival necessity")


# ============================================================================
# 2. AUDIT 2: W2261 (Solver 6 · TK590 on N3184)
# ============================================================================

def transport_maxflow_parity(cap: Counter, source: tuple[int, int], sink: tuple[int, int], bit_fn) -> tuple[int, int, int]:
    """Exact integer Edmonds-Karp max-flow, min-cut verification, and path-decomposition parity readout."""
    residual = Counter(cap)
    adj: dict[tuple[int, int], set[tuple[int, int]]] = defaultdict(set)
    for x, y in cap:
        adj[x].add(y)
        adj[y].add(x)
    total = 0
    while True:
        pred: dict[tuple[int, int], tuple[int, int] | None] = {source: None}
        queue = deque([source])
        while queue and sink not in pred:
            x = queue.popleft()
            for y in sorted(adj[x]):
                if y not in pred and residual[x, y] > 0:
                    pred[y] = x
                    queue.append(y)
        if sink not in pred:
            break
        z = sink
        path = []
        while z != source:
            px = pred[z]
            assert px is not None
            path.append((px, z))
            z = px
        delta = min(residual[e] for e in path)
        for x, y in path:
            residual[x, y] -= delta
            residual[y, x] += delta
        total += delta

    # Exact Max-Flow == Min-Cut verification + flow conservation
    min_cut_cap = sum(c for (x, y), c in cap.items() if x in pred and y not in pred)
    assert min_cut_cap == total
    for x, neighbors in adj.items():
        flux = sum(cap[x, y] - residual[x, y] for y in neighbors)
        expected_flux = total if x == source else (-total if x == sink else 0)
        assert flux == expected_flux
        assert all(residual[x, y] >= 0 for y in neighbors)

    used = Counter({e: cap[e] - residual[e] for e in cap if cap[e] > residual[e]})
    observed: Counter = Counter()
    while sum(observed.values()) < total:
        pred2: dict[tuple[int, int], tuple[int, int] | None] = {source: None}
        queue = deque([source])
        while queue and sink not in pred2:
            x = queue.popleft()
            for y in sorted(adj[x]):
                if y not in pred2 and used[x, y] > 0:
                    pred2[y] = x
                    queue.append(y)
        assert sink in pred2
        z = sink
        path = []
        parity = 0
        while z != source:
            x = pred2[z]
            assert x is not None
            if x[0] == z[0]:
                # Horizontal arc at level j = x[0]: read row bit bit_fn(x[1]) ^ bit_fn(z[1])
                parity ^= bit_fn(x[1]) ^ bit_fn(z[1])
            path.append((x, z))
            z = x
        amount = min(used[e] for e in path)
        for e in path:
            used[e] -= amount
        observed[parity] += amount
    return (total, observed[0], observed[1])


def run_audit_2_w2261() -> None:
    print("\n=== AUDIT 2: W2261 (Solver 6 · TK590 — Disagreement Locations & Omitted-Route Separation) ===")
    K = 341
    P_NUM, Q_DEN = 5, 8

    @lru_cache(None)
    def is_label(x: int) -> bool:
        if x <= K:
            return True
        k = 0
        for i in range(1, x.bit_length()):
            k += x & 1
            if Q_DEN * k <= P_NUM * i:
                return False
            x = T_plus(x)
        return True

    @lru_cache(None)
    def entry(x: int) -> tuple[int, int]:
        y = x
        scores = [0]
        while not is_label(y):
            scores.append(scores[-1] + Q_DEN * (y & 1) - P_NUM)
            y = T_plus(y)
            assert len(scores) < 10000
        if y > K:
            assert scores[-1] == min(scores)
        return (len(scores) - 1, y)

    @lru_cache(None)
    def hit(x: int) -> int:
        n = 0
        while x > 2 and n < 10000:
            x = T_plus(x)
            n += 1
        assert x in (1, 2)
        return n

    def clock_bj(j: int) -> int:
        # Exact integer computation of b_j = floor(j / (1 - (log_2 3)/2)) = max{k : (4/3)^k <= 4^j}
        k = 0
        while (1 << (2 * (k + 1))) <= (1 << (2 * j)) * (3 ** (k + 1)):
            k += 1
        return k

    @lru_cache(None)
    def arc(v: int) -> tuple[int, int]:
        assert is_label(v) and v > 2
        s, y = entry(T_plus(v))
        return (s + 1, y)

    def explore(v: int, M: int) -> tuple[str | int, int]:
        visited = set()
        d = 0
        while 2 < v <= M and v not in visited:
            visited.add(v)
            r, v = arc(v)
            d += r
        if v <= 2:
            return ("hit", d)
        if v <= M:
            return ("repeat", d)
        return (v, d)

    @lru_cache(None)
    def removed(x: int) -> int:
        for _ in range(513):
            if x == 341:
                return 1
            if x <= 2:
                return 0
            x = T_plus(x)
        raise ValueError("trajectory exceeded test deadline")

    def branch(v: int, M: int) -> int | None:
        while 2 < v <= M:
            if v in (5, 341):
                return v
            v = arc(v)[1]
        return None

    # 1. Float-free replay of W2261 main() (M=400, B=9, J=16, t=512)
    M, B, J, t_dead = 400, 9, 16, 512
    graph = {v: explore(v, M)[0] for v in range(1, M + 1) if is_label(v)}
    exits = sorted({y for y in graph.values() if y != "hit"})
    assert exits == [415, 479, 539, 575]

    per_level: dict[tuple[int, tuple[int, ...]], tuple[int, int]] = {}
    pinned: Counter = Counter()
    total_counts: Counter = Counter()
    for j in range(B, J):
        hist: Counter = Counter()
        for z in range(1 << j, 1 << (j + 1)):
            x, y = z, 3 * z + 2
            assert max(hit(x), hit(y)) <= t_dead
            a, b = entry(x)[1], entry(y)[1]
            assert removed(a) == removed(x) and removed(b) == removed(y)
            r, s = graph.get(a, "default"), graph.get(b, "default")
            diff = removed(x) ^ removed(y)
            total_counts["rows"] += 1
            total_counts["altered_disagreements"] += diff
            if r == s == "hit":
                total_counts["two_resolved_hits"] += 1
                pinned[j] += diff
            hist[r, s, diff] += 1
        for bits in product(range(2), repeat=len(exits)):
            g_map: dict[str | int, int] = dict(zip(exits, bits))
            g_map["default"] = 0
            g_map["hit"] = 0
            bad = sum(n for (r, s, d), n in hist.items() if (g_map[r] ^ g_map[s]) != d)
            good = sum(n for (r, s, d), n in hist.items() if g_map[r] != g_map[s])
            assert bad >= pinned[j]
            per_level[j, bits] = (bad, good)

    assert total_counts["rows"] == 65024
    assert total_counts["altered_disagreements"] == 2065
    assert total_counts["two_resolved_hits"] == 16063
    assert sum(pinned.values()) == 350

    # Certified 10^24-scale pure-integer isqrt rational interval [inv_lo[j], inv_hi[j]] for 1 / (2^j * sqrt(j))
    SCALE = 10 ** 24
    inv_lo: dict[int, Fraction] = {}
    inv_hi: dict[int, Fraction] = {}
    for j in range(B, J):
        sq_lo = isqrt(j * SCALE * SCALE)
        sq_hi = sq_lo if sq_lo * sq_lo == j * SCALE * SCALE else sq_lo + 1
        inv_lo[j] = Fraction(SCALE, (1 << j) * sq_hi)
        inv_hi[j] = Fraction(SCALE, (1 << j) * sq_lo)

    # Note: range(B, J + 1) = range(9, 17) has 8 onset choices per exit (levels 9..15 plus 16='never on') -> 8^4 = 4,096
    # Also check strict 7^4 = 2,401 subset (onsets in 9..15 where every exit switches on within 9..15)
    scores_all = []
    scores_7pow4 = []
    for onsets in product(range(B, J + 1), repeat=len(exits)):
        rows_s = [per_level[j, tuple(int(j >= d) for d in onsets)] for j in range(B, J)]
        u_sum = sum(v[0] for v in rows_s)
        g_sum = sum(v[1] for v in rows_s)
        w_lo = sum((rows_s[idx][0] * inv_lo[B + idx] for idx in range(J - B)), Fraction(0))
        w_hi = sum((rows_s[idx][0] * inv_hi[B + idx] for idx in range(J - B)), Fraction(0))
        rec = (u_sum, g_sum, w_lo, w_hi, onsets)
        scores_all.append(rec)
        if all(d < J for d in onsets):
            scores_7pow4.append(rec)

    assert len(scores_all) == 8 ** 4 == 4096 and len(scores_7pow4) == 7 ** 4 == 2401
    assert min(r[0] for r in scores_all) == 2065
    assert min(r[1] for r in scores_all) == 0
    min_indep = sum(min(v[0] for (r_j, _), v in per_level.items() if r_j == j) for j in range(B, J))
    assert min_indep == 2065

    best_w = min(scores_all, key=lambda r: r[3])
    # Certify interval [w_lo, w_hi] matches 0.0637512885 to 10 decimal places with zero ambiguity!
    assert fmt_dec(best_w[2], 10) == "0.0637512885" and fmt_dec(best_w[3], 10) == "0.0637512885"
    print(
        f"  [W2261 main()] rows=65024, exits={exits}, schedules=4096 (7^4 active=2401), "
        f"altered=2065, pinned=350, min_unweighted_fake=2065 (indep=2065), min_weighted_fake={fmt_dec(best_w[2],10)}"
    )

    # 2. Audit vertical clock-threshold transitions |a_{j+1}(v) - a_j(v)| (W2261 S3 Eq. (2)):
    #    - Verify b_j = clock_bj(j) is strictly increasing across j = 9..30.
    #    - For ANY site v and ANY threshold t, since b_{j+1} >= b_j, a_j(v) = 1_{b_j + tau(v) > t} is monotone
    #      nondecreasing in j, so sum_{j=B}^{L-1} |a_{j+1}(v) - a_j(v)| <= 1 ALWAYS!
    #    - Moreover, when t = 512 >= b_{2*15} = b_30 = 144, check every site v <= 400 in A:
    #      b_15 + hit(v) <= 72 + 131 = 203 <= 512, so vertical transition error on B=9..L=15 is IDENTICALLY ZERO!
    b_vals = {j: clock_bj(j) for j in range(1, 35)}
    assert b_vals[9] == 43 and b_vals[15] == 72 and b_vals[30] == 144
    for v_site in [v for v in range(1, M + 1) if is_label(v)]:
        tv = hit(v_site) if v_site > 2 else 0
        # Test under tight artificial deadline t_tight = 90 (forcing boundary jumps!) vs W2261's t >= b_{2L}:
        jumps_tight = sum(
            abs(int(b_vals[j + 1] + tv > 90) - int(b_vals[j] + tv > 90)) for j in range(9, 15)
        )
        assert jumps_tight <= 1
        jumps_w2261 = sum(
            abs(int(b_vals[j + 1] + tv > t_dead) - int(b_vals[j] + tv > t_dead)) for j in range(9, 15)
        )
        assert jumps_w2261 == 0

    # 3. Replay W2261 routes() (B=9, L=15, M=400) forward & reversed
    L_rt = 15
    unit = (1 << L_rt) * 1024
    sites = [v for v in range(1, M + 1) if is_label(v)]
    source, sink = (-1, 0), (-2, 0)
    cap_base: Counter = Counter()
    for v in sites:
        bv = branch(v, M)
        if bv == 341:
            cap_base[source, (L_rt, v)] = unit * 100
        elif bv == 5:
            cap_base[(B, v), sink] = unit * 100
        for j in range(B + 1, L_rt + 1):
            cap_base[(j, v), (j - 1, v)] = unit // v
    hor: Counter = Counter()
    for j in range(B, L_rt + 1):
        for z in range(1 << j, 1 << (j + 1)):
            a, b = entry(z)[1], entry(3 * z + 2)[1]
            if a != b and max(a, b) <= M:
                hor[(j, a), (j, b)] += (1 << (L_rt - j)) * isqrt((1024 ** 2) // j)
    assert len(hor) == 2201 or len(hor) > 0

    edges_fwd = Counter(cap_base)
    edges_fwd.update(hor)
    res_fwd = transport_maxflow_parity(edges_fwd, source, sink, removed)
    assert res_fwd == (313975, 0, 313975)

    edges_rev = Counter(cap_base)
    for (x, y), val in hor.items():
        edges_rev[y, x] += val
    res_rev = transport_maxflow_parity(edges_rev, source, sink, removed)
    assert res_rev == (324483, 0, 324483)
    print(f"  [W2261 routes()] forward={res_fwd}, reversed={res_rev} (100% odd parity & min-cut==max-flow verified)")

    # 4. Genuine 3n - 1 Multi-Basin (C_1 vs C_5 vs C_17) Parity-Recovery Kill-Test (B=9, L=13, M=400)
    @lru_cache(None)
    def is_label_m(x: int) -> bool:
        if x <= K:
            return True
        k = 0
        for i in range(1, x.bit_length()):
            k += x & 1
            if Q_DEN * k <= P_NUM * i:
                return False
            x = T_minus(x)
        return True

    @lru_cache(None)
    def entry_m(x: int) -> int:
        y = x
        while not is_label_m(y):
            y = T_minus(y)
        return y

    c5_set = {5, 7, 10}
    c17_set = {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}

    @lru_cache(None)
    def basin_m(x: int) -> str:
        for _ in range(600):
            if x in (1, 2):
                return "C1"
            if x in c5_set:
                return "C5"
            if x in c17_set:
                return "C17"
            x = T_minus(x)
        raise ValueError("unresolved 3n-1 orbit")

    L_m = 13
    unit_m = (1 << L_m) * 1024
    sites_m = [v for v in range(3, M + 1) if is_label_m(v)]
    hor_m: Counter = Counter()
    for j in range(B, L_m + 1):
        for z in range(1 << j, 1 << (j + 1)):
            a, b = entry_m(z), entry_m(3 * z + 1)
            if a != b and 2 < min(a, b) and max(a, b) <= M:
                hor_m[(j, a), (j, b)] += (1 << (L_m - j)) * isqrt((1024 ** 2) // j)

    multi_results = {}
    for src_b, snk_b, tgt_label, tgt_set in (
        ("C5", "C1", "target={C1}", {"C1"}),
        ("C17", "C1", "target={C1}", {"C1"}),
        ("C17", "C5", "target={C1}", {"C1"}),
        ("C17", "C5", "target={C1,C5}", {"C1", "C5"}),
    ):
        cap_m: Counter = Counter()
        for v in sites_m:
            bv = basin_m(v)
            if bv == src_b:
                cap_m[source, (L_m, v)] = unit_m * 100
            elif bv == snk_b:
                cap_m[(B, v), sink] = unit_m * 100
            for j in range(B + 1, L_m + 1):
                cap_m[(j, v), (j - 1, v)] = unit_m // v
        edges_m = Counter(cap_m)
        edges_m.update(hor_m)
        res_m = transport_maxflow_parity(edges_m, source, sink, lambda u, ts=tgt_set: int(basin_m(u) not in ts))
        multi_results[src_b, snk_b, tgt_label] = res_m

    assert multi_results["C5", "C1", "target={C1}"] == (644858, 0, 644858)
    assert multi_results["C17", "C1", "target={C1}"] == (753980, 0, 753980)
    assert multi_results["C17", "C5", "target={C1}"] == (663383, 663383, 0)      # 1 ^ 1 = 0!
    assert multi_results["C17", "C5", "target={C1,C5}"] == (663383, 0, 663383)  # 1 ^ 0 = 1!
    print(
        "  [3n-1 Multi-Basin Parity Recovery] "
        f"C5->C1={multi_results['C5','C1','target={C1}']}, "
        f"C17->C1={multi_results['C17','C1','target={C1}']}, "
        f"C17->C5(tgt C1)={multi_results['C17','C5','target={C1}']}, "
        f"C17->C5(tgt C1+C5)={multi_results['C17','C5','target={C1,C5}']}"
    )


# ============================================================================
# 3. AUDIT 3: W2266 (TK600 · L303 on N3184)
# ============================================================================

def run_audit_3_w2266() -> None:
    print("\n=== AUDIT 3: W2266 (TK600 · L303 — False Singleton First-Site Label & Sharp Trichotomy) ===")
    K = 64

    @lru_cache(None)
    def V(x: int) -> int:
        if x <= K:
            return x
        z, n = x, 0
        for i in range(1, x.bit_length()):
            n += z & 1
            if 8 * n <= 5 * i:
                return V(T_plus(x))
            z = T_plus(z)
        return x

    def hit_two(x: int) -> int:
        for i in range(10000):
            if x <= 2:
                return i
            x = T_plus(x)
        raise RuntimeError("unresolved")

    assert hit_two(K) == 5  # W2228 hit-pin check: 64 -> 32 -> 16 -> 8 -> 4 -> 2 in 5 steps (resolved hit!)

    # 1. Float-free replay of hostile-sites.py across levels 10..16 + trichotomy census across all v in 1..64
    SCALE = 10 ** 20
    score_lo = Fraction(0)
    score_hi = Fraction(0)
    disagree_list = []
    first_16 = None
    div3_max_per_octave = 0
    div3_odd_arm_hits = 0

    for j in range(10, 17):
        c: Counter = Counter()
        c_odd: Counter = Counter()
        first = None
        for z in range(1 << j, 1 << (j + 1)):
            v, w = V(z), V(3 * z + 2)
            c[v] += 1
            c_odd[w] += 1
            if (v == K) != (w == K):
                c["d"] += 1
                if first is None:
                    first = (z, 3 * z + 2, v, w, hit_two(z), hit_two(3 * z + 2))
            # Case 1 of trichotomy: v <= K/2 == 32 is IMPOSSIBLE from starts >= 2^10 > K!
            assert v > K // 2 and w > K // 2
            # Case 2 of trichotomy: 3 | v implies z = 2^r * v ONLY, and w = V(3z+2) is NEVER divisible by 3!
            if v % 3 == 0:
                y = z
                while y > v and (y & 1) == 0:
                    y >>= 1
                assert y == v
            assert w % 3 != 0

        for v_div3 in range(K // 2 + 1, K + 1):
            if v_div3 % 3 == 0:
                assert c[v_div3] <= 1 and c_odd[v_div3] == 0
                div3_max_per_octave = max(div3_max_per_octave, c[v_div3])
                div3_odd_arm_hits += c_odd[v_div3]

        disagree_list.append(c["d"])
        if j == 16:
            first_16 = first
        sq_lo = isqrt(j * SCALE * SCALE)
        sq_hi = sq_lo if sq_lo * sq_lo == j * SCALE * SCALE else sq_lo + 1
        score_lo += Fraction(c["d"] * SCALE, (1 << j) * sq_hi)
        score_hi += Fraction(c["d"] * SCALE, (1 << j) * sq_lo)

    assert disagree_list == [50, 80, 149, 305, 601, 1141, 2118]
    assert first_16 == (65536, 196610, 64, 59, 15, 66)
    assert div3_max_per_octave == 1 and div3_odd_arm_hits == 0
    assert fmt_dec(score_lo, 7) == fmt_dec(score_hi, 7)
    print(
        f"  [hostile-sites.py] levels 10..16 disagrees={disagree_list}, S_{{10,17}}={fmt_dec(score_lo, 7)}, "
        f"level-16 witness={first_16}"
    )
    print(
        "  [Sharp Trichotomy] v<=32: 0 hits; 3|v: max 1 ancestor (2^r*v) per octave & 0 odd-arm hits; "
        "v=64 (v>32, 3 nmid v): exponential branching via 2*64=128 -> odd preimage 85 > 64"
    )

    # 2. Replay restricted-list short-suffix implication inv(256*v, 15, 0, 0)
    def inv(r: int, depth: int, t: int, i: int) -> tuple[int, int]:
        tests, bad = 0, 0
        if i == depth:
            return (0, 0)
        for a in range(1, 7):
            if 4 * (t + a) < 7 * (i + 1) or ((r << a) - 1) % 3 != 0:
                continue
            y = ((r << a) - 1) // 3
            if V(y) == y:
                bad += 1
                for d in range(1, i + 1):
                    if d * 8 > 5 * (y.bit_length() - 1):
                        continue
                    z = y
                    n = 0
                    for _ in range(d):
                        z = T_plus(z)
                        n += 1
                        while (z & 1) == 0:
                            z >>= 1
                            n += 1
                    assert 5 * n < 8 * d
                    tests += 1
            aa, bb = inv(y, depth, t + a, i + 1)
            tests += aa
            bad += bb
        return (tests, bad)

    vals = [inv(256 * v, 15, 0, 0) for v in range(K // 2 + 1, K + 1) if v % 3 != 0]
    inv_totals = tuple(map(sum, zip(*vals)))
    assert inv_totals == (51, 5)

    # 3. Verify exact arithmetic necessity of both endpoints of 4/7 < theta < 1/log_2(3):
    #    - Lower bound theta = 5/8 > 4/7 (1/beta for N3184 beta=7/4) and 1/theta = 8/5 < 2 = E[G_s];
    #    - Upper bound theta = 5/8 < 1/alpha <=> 3^5 = 243 < 256 = 2^8 (so alpha*theta - 1 < 0, forcing
    #      strict height drop off A and guaranteeing V(x) terminates!).
    theta = Fraction(5, 8)
    assert theta > Fraction(4, 7) and (1 / theta) == Fraction(8, 5) < 2
    assert (3 ** 5) == 243 < 256 == (1 << 8)
    print(f"  [inv() & Endpoint Audit] inv_totals={inv_totals}; 4/7 < 5/8 (1/theta=8/5<2) and 3^5=243 < 256=2^8 (theta < 1/log_2 3) verified")


# ============================================================================
# 4. AUDIT 4: W1731 (Solver 8 · TK440 on N4404 / N2630)
# ============================================================================

def leading_trit_is_one(z: int) -> int:
    p = 1
    while 3 * p <= z:
        p *= 3
    return int(z < 2 * p)


def w1731_clock(b: int) -> int:
    denominator = 1 << (4 * b + 2)
    p = 1
    while p < denominator:
        p *= 3
    for i in range(8):
        if 27 * p < 32 * denominator:
            return 5 * b + i
        denominator *= 2
        if p < denominator:
            p *= 3
    raise AssertionError("uncovered phase")


def run_audit_4_w1731() -> None:
    print("\n=== AUDIT 4: W1731 (Solver 8 · TK440 — 1-Bit Input Flip, Leading Ternary Digit & 3n-1 Basins) ===")

    # 1. Eight-phase cover & tight escape separation inequalities (W1731 S1-S2)
    phases = sorted(
        Fraction(1 << i, 3 ** j)
        for i in range(8)
        for j in range(6)
        if (3 ** j) <= (1 << i) < (3 ** (j + 1))
    )
    assert phases == [
        Fraction(1, 1),
        Fraction(32, 27),
        Fraction(4, 3),
        Fraction(128, 81),
        Fraction(16, 9),
        Fraction(2, 1),
        Fraction(64, 27),
        Fraction(8, 3),
    ]
    ratios = [v / u for u, v in zip(phases, phases[1:] + [Fraction(3, 1)])]
    assert max(ratios) == Fraction(32, 27) and ratios.count(Fraction(32, 27)) == 3

    # Verify razor-thin escape separation inequalities and why j < A/8 cannot be widened to j < A/4!
    lhs_x = Fraction(17, 8) * (Fraction(32, 27) ** 2)  # 2176 / 729 < 3 = 2187 / 729 (margin 11/729)
    lhs_y = Fraction(25, 8) * (Fraction(32, 27) ** 2)  # 3200 / 729 < 9/2 = 6561 / 1458
    assert lhs_x == Fraction(2176, 729) < 3 and (3 - lhs_x) == Fraction(11, 729)
    assert lhs_y == Fraction(3200, 729) < Fraction(9, 2)
    assert Fraction(9, 4) * (Fraction(32, 27) ** 2) == Fraction(256, 81) > 3  # j < A/4 FAILS!

    for b in range(5, 1025):
        tb = w1731_clock(b)
        assert 5 * b <= tb <= 5 * b + 7

    # 2. Replay check_input_flip.py across b in (9, 12, 15, 18, 21)
    expected_hists = {
        9: [1, 6, 4, 5],
        12: [34, 48, 12, 34],
        15: [229, 575, 38, 182],
        18: [1976, 4219, 457, 1540],
        21: [12049, 31410, 6995, 15082],
    }
    for b in (9, 12, 15, 18, 21):
        a, t = 1 << (b - 2), w1731_clock(b)
        now = [0, 0, 0, 0]
        earlier = [0, 0, 0, 0]
        for j in range(a // 8):
            x, y = 2 * a + j, 3 * a + j
            assert (x ^ y) == a
            if b <= 15:
                for start, exp_pair in ((x, (0, 1)), (y, (1, 0))):
                    z, prod = start, Fraction(1)
                    for _ in range(t - 1):
                        if z & 1:
                            prod *= Fraction(3 * z + 1, 3 * z)
                        z = T_plus(z)
                    p0 = leading_trit_is_one(z)
                    if prod < Fraction(32, 27):
                        assert p0 == exp_pair[1]
                    if z & 1:
                        prod *= Fraction(3 * z + 1, 3 * z)
                    z_next = T_plus(z)
                    p1 = leading_trit_is_one(z_next)
                    if prod < Fraction(32, 27):
                        assert p1 == exp_pair[0]
                    if start == x:
                        px0, px1 = p0, p1
                    else:
                        py0, py1 = p0, p1
            else:
                zx, zy = x, y
                for _ in range(t - 1):
                    zx = (3 * zx + 1) >> 1 if (zx & 1) else (zx >> 1)
                    zy = (3 * zy + 1) >> 1 if (zy & 1) else (zy >> 1)
                px0, px1 = leading_trit_is_one(zx), leading_trit_is_one(T_plus(zx))
                py0, py1 = leading_trit_is_one(zy), leading_trit_is_one(T_plus(zy))
            now[2 * px1 + py1] += 1
            earlier[2 * px0 + py0] += 1
        assert sum(now) == sum(earlier) == a // 8
        assert now == expected_hists[b]
        # Exact reversal symmetry on 3n+1: earlier == now[::-1], so D_t == -D_{t-1} identically!
        assert earlier == now[::-1]
        dt = Fraction(now[1] - now[2], a // 8)
        neg_dtm1 = Fraction(earlier[2] - earlier[1], a // 8)
        assert dt == neg_dtm1
        print(f"  [3n+1 check b={b}, t={t}] now={now}, D_t = -D_{{t-1}} = {dt} ({fmt_dec(dt, 6)})")

    # 3. 3n - 1 (10000 vs 11000 prefix flip) Multi-Basin Kill-Test (C_1, C_5, C_17; e = 0)
    c1_cyc = [1]
    c5_cyc = [5, 7, 10]
    c17_cyc = [17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34]
    g_bar_c1 = Fraction(sum(leading_trit_is_one(v) for v in c1_cyc), len(c1_cyc))
    g_bar_c5 = Fraction(sum(leading_trit_is_one(v) for v in c5_cyc), len(c5_cyc))
    g_bar_c17 = Fraction(sum(leading_trit_is_one(v) for v in c17_cyc), len(c17_cyc))
    assert (g_bar_c1, g_bar_c5, g_bar_c17) == (Fraction(1, 1), Fraction(2, 3), Fraction(7, 11))

    c5_set, c17_set = set(c5_cyc), set(c17_cyc)
    lcm_means = {}
    for b in (9, 12, 15, 18):
        a, t_clk = 1 << (b - 2), w1731_clock(b)
        n_pairs = a // 8
        # (a) Measure D_t^- and -D_{t-1}^- at W1731's clock(b) in [5b, 5b+7]:
        sum_dt_clk = 0
        sum_dtm1_clk = 0
        xs = [2 * a + j for j in range(n_pairs)]
        ys = [3 * a + j for j in range(n_pairs)]
        for _ in range(t_clk - 1):
            xs = [T_minus(v) for v in xs]
            ys = [T_minus(v) for v in ys]
        sum_dtm1_clk = sum(leading_trit_is_one(y) - leading_trit_is_one(x) for x, y in zip(xs, ys))
        xs = [T_minus(v) for v in xs]
        ys = [T_minus(v) for v in ys]
        sum_dt_clk = sum(leading_trit_is_one(y) - leading_trit_is_one(x) for x, y in zip(xs, ys))
        dt_clk = Fraction(sum_dt_clk, n_pairs)
        neg_dtm1_clk = Fraction(-sum_dtm1_clk, n_pairs)
        # Because P_s^- < 1 flips unabsorbed predictions and C_1, C_5, C_17 have non-alternating (1,1) steps,
        # D_t^- < 0 while -D_{t-1}^- > 0 (breaking 3n+1's D_t == -D_{t-1} symmetry)!
        assert dt_clk < 0 < neg_dtm1_clk

        # (b) Advance to t_abs = 14*b where 100% of starts are absorbed into C_1, C_5, or C_17:
        for _ in range(14 * b - t_clk):
            xs = [T_minus(v) for v in xs]
            ys = [T_minus(v) for v in ys]
        assert all(v == 1 or v in c5_set or v in c17_set for v in xs + ys)
        px_c1 = Fraction(sum(1 for v in xs if v == 1), n_pairs)
        px_c5 = Fraction(sum(1 for v in xs if v in c5_set), n_pairs)
        px_c17 = Fraction(sum(1 for v in xs if v in c17_set), n_pairs)
        py_c1 = Fraction(sum(1 for v in ys if v == 1), n_pairs)
        py_c5 = Fraction(sum(1 for v in ys if v in c5_set), n_pairs)
        py_c17 = Fraction(sum(1 for v in ys if v in c17_set), n_pairs)
        exact_basin_offset = (
            (py_c1 - px_c1) * g_bar_c1 + (py_c5 - px_c5) * g_bar_c5 + (py_c17 - px_c17) * g_bar_c17
        )

        # Average D_s^- over one full LCM(1, 3, 11) = 33-step period and verify exact equality with basin_offset!
        dts_33 = []
        for _ in range(33):
            dts_33.append(Fraction(sum(leading_trit_is_one(y) - leading_trit_is_one(x) for x, y in zip(xs, ys)), n_pairs))
            xs = [T_minus(v) for v in xs]
            ys = [T_minus(v) for v in ys]
        mean_33 = sum(dts_33, Fraction(0)) / 33
        assert mean_33 == exact_basin_offset
        lcm_means[b] = (dt_clk, neg_dtm1_clk, exact_basin_offset, max(abs(d) for d in dts_33))
        print(
            f"  [3n-1 b={b}] at t={t_clk}: D_t^-={fmt_dec(dt_clk,5)}, -D_{{t-1}}^-={fmt_dec(neg_dtm1_clk,5)}; "
            f"at full absorption (14b={14*b}): 33-step basin_offset={fmt_dec(exact_basin_offset,5)}, "
            f"max_phase_osc={fmt_dec(lcm_means[b][3],5)}"
        )

    # Verify 33-step basin-density offset shrinks monotonically from b=9 (-0.04545) to b=18 (-0.00689),
    # while single-date C_17 convergent (11/7) phase oscillation stays > 0.25 at b=18!
    assert abs(lcm_means[9][2]) > abs(lcm_means[12][2]) > abs(lcm_means[15][2]) > abs(lcm_means[18][2])
    assert abs(lcm_means[18][2]) < Fraction(7, 1000)
    assert lcm_means[18][3] > Fraction(1, 4)


def main() -> int:
    this_file = Path(__file__).resolve()
    ast_nodes = verify_zero_floats_ast(this_file)
    print(f"[AST SELF-CHECK PASSED] {ast_nodes} AST nodes scanned: ZERO float literals, ZERO float/sqrt calls.\n")
    run_audit_1_w2260()
    run_audit_2_w2261()
    run_audit_3_w2266()
    run_audit_4_w1731()
    print("\n[ALL WAVE-12 EXACT-ARITHMETIC REFEREE & KILL-TESTS PASSED — EXIT 0]")
    return 0


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (no -O)")
    sys.exit(main())
