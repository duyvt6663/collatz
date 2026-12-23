#!/usr/bin/env python3
"""Wave-10 Adversarial Mathematical Referee & Exact-Arithmetic Kill-Test Suite.

Targets audited in pure exact integer / fractions.Fraction arithmetic
(ZERO floating-point objects anywhere in assertions or computations):
  1. W2055 (N4820 / #14110 / TK548, Solver 8):
     "An aligned binary block has the relative binomial count law even at
      exponentially rare counts before contraction" (especially §§2-3).
  2. W1982 (TK536 / N4753, Solver 10):
     "The two last success branches separately force both quartet signs at
      the central deadline and at infinity".
  3. W1705 (TK437 / N4080 / N4353, Solver 10):
     "A low ordered score forces exponential descent, yet matched descending
      paths can score exactly two and N".
"""

import ast
import inspect
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, comb, floor, gcd, isqrt


def fmt_q(val, places=6):
    """Format exact Fraction as integer decimal string without using float."""
    q = Q(val)
    sign = "-" if q < 0 else ""
    q = abs(q)
    scaled = (q.numerator * (10 ** places)) // q.denominator
    whole, frac = divmod(scaled, 10 ** places)
    return f"{sign}{whole}.{frac:0{places}d}"


# ============================================================================
# Dynamics helpers (3n+1 shortcut T_+ and 3n-1 mirror shortcut T_-)
# ============================================================================

def T_plus(x):
    return (3 * x + 1) // 2 if (x & 1) else (x >> 1)


def T_minus(x):
    return (3 * x - 1) // 2 if (x & 1) else (x >> 1)


def evolve_plus(x, steps):
    k = 0
    for _ in range(steps):
        if x & 1:
            k += 1
            x = (3 * x + 1) >> 1
        else:
            x >>= 1
    return k, x


def evolve_minus(x, steps):
    k = 0
    for _ in range(steps):
        if x & 1:
            k += 1
            x = (3 * x - 1) >> 1
        else:
            x >>= 1
    return k, x


def odd_step_plus(x):
    z = 3 * x + 1
    q = (z & -z).bit_length() - 1
    return z >> q, q


def odd_step_minus(x):
    z = 3 * x - 1
    q = (z & -z).bit_length() - 1
    return z >> q, q


# ============================================================================
# SUITE 1: W2055 (N4820 / #14110 / TK548) — §§1-4 & Boundary Kill Tests
# ============================================================================

def w2055_ideal(m, a):
    views = Counter()
    for x in range(a, 3 * (1 << m), 3):
        y, out = evolve_plus(x, m)
        views[y, out % (3 ** (y + 1))] += 1
    return views


def w2055_progression(lo, width, mod, d):
    p = ceil(lo)
    return range(p + (d - p) % mod, ceil(lo + width), mod)


def w2055_replay_single(b, n, i, v, m):
    W = Q((1 << b) * (3 ** v), 1 << i)
    total = 1 << (n - b)
    assert i + 1 + m <= n and W >= 4 * (1 << m)
    length = W * Q(3, 2)
    views = [w2055_ideal(m, a) for a in range(3)]
    delta = Counter()
    for a, view in enumerate(views):
        for key, c in view.items():
            delta[key] += c * (2 if a == 2 else -1)
    assert sum(delta.values()) == 0
    j = n - i - 1 - m
    for y, d in delta:
        unit = 3 ** (y + 1)
        width = length * Q(3 ** y, 1 << m)
        merged = Counter()
        for u in range(total):
            line = w2055_progression(u * width, width, unit, d)
            assert abs(Q(len(line)) - W / (2 << m)) <= Q(1)
            merged.update(evolve_plus(x, j)[0] for x in line)
        assert merged == Counter({k: (3 ** v) * comb(j, k) for k in range(j + 1)})
    for u in range(total):
        counts = []
        for a in range(3):
            xs = w2055_progression(u * length, length, 3, a)
            actual = Counter(evolve_plus(x, m + j)[0] for x in xs)
            counts.append([Q(actual[k], len(xs)) for k in range(m + j + 1)])
            for offset in (0, 1):
                z0 = (u + offset) * 3 * (1 << m)
                translated = Counter()
                for x in range(a + z0, a + z0 + 3 * (1 << m), 3):
                    y, end = evolve_plus(x, m)
                    translated[y, end % (3 ** (y + 1))] += 1
                assert translated == views[a]
        calc = [Q(0)] * (m + j + 1)
        for (y, d), weight in delta.items():
            width = length * Q(3 ** y, 1 << m)
            line = w2055_progression(u * width, width, 3 ** (y + 1), d)
            for x in line:
                calc[y + evolve_plus(x, j)[0]] += Q(weight, 3 * (1 << m) * len(line))
        error = sum(
            abs(calc[k] - counts[2][k] + (counts[0][k] + counts[1][k] + counts[2][k]) * Q(1, 3))
            for k in range(len(calc))
        )
        assert error <= Q(12 * (1 << m), 1) / W
    return total, len(delta)


def exact_real_interval_L(lo, hi, j):
    """Exact count distribution L_j([lo, hi); .) for floor(Unif(lo, hi)) in Q."""
    lo = Q(lo)
    hi = Q(hi)
    W = hi - lo
    assert W > 0
    a = floor(lo)
    b_end = floor(hi)
    dist = [Q(0)] * (j + 1)
    if a == b_end:
        dist[evolve_plus(a, j)[0]] += Q(1)
        return dist
    w_left = Q(a + 1) - lo
    if w_left > 0:
        dist[evolve_plus(a, j)[0]] += w_left / W
    for m_int in range(a + 1, b_end):
        dist[evolve_plus(m_int, j)[0]] += Q(1) / W
    w_right = hi - Q(b_end)
    if w_right > 0:
        dist[evolve_plus(b_end, j)[0]] += w_right / W
    assert sum(dist) == Q(1)
    return dist


def block_count_matrix(b, n, step_evolve=evolve_plus):
    total_u = 1 << (n - b)
    block = 1 << b
    mat = [[0] * (n + 1) for _ in range(total_u)]
    for u in range(total_u):
        base = u << b
        row = mat[u]
        for r in range(block):
            row[step_evolve(base + r, n)[0]] += 1
    for k in range(n + 1):
        assert sum(mat[u][k] for u in range(total_u)) == comb(n, k)
    return mat


def rel_l1_from_matrix(mat, b, n):
    total_u = 1 << (n - b)
    block = 1 << b
    out = {}
    for k in range(n + 1):
        pk = Q(comb(n, k), 1 << n)
        l1 = sum(abs(Q(mat[u][k], block) - pk) for u in range(total_u)) * Q(1, total_u)
        out[k] = l1 / pk
    return out


def run_suite_w2055():
    print("=== SUITE 1: W2055 (N4820 / #14110 / TK548) ===")

    # 1A. Exact replay of check_rare_counts.py
    trials = [
        w2055_replay_single(8, 12, i, v, m)
        for i in range(7)
        for v in range(min(3, i) + 1)
        for m in range(1, 5)
        if (256 * (3 ** v)) >= (4 << (m + i))
    ]
    n_branches = len(trials)
    n_intervals = sum(x for x, _ in trials)
    n_progs = sum(y for _, y in trials)
    assert (n_branches, n_intervals, n_progs) == (71, 1136, 1215)
    print(f"[1A] check_rare_counts replay PASS: branches={n_branches}, "
          f"intervals={n_intervals}, progressions={n_progs}")

    # 1B. Exact stopping-cut tree telescoping identity (§§2-3) with fractional W
    for (b, n, w_min) in [(4, 7, Q(4)), (5, 8, Q(8))]:
        total_u = 1 << (n - b)
        block = 1 << b
        p_n = [Q(comb(n, k), 1 << n) for k in range(n + 1)]
        for u in range(total_u):
            P_u = [Q(0)] * (n + 1)
            for r in range(block):
                P_u[evolve_plus((u << b) + r, n)[0]] += Q(1, block)
            assert exact_real_interval_L(Q(u << b), Q((u + 1) << b), n) == P_u

            sum_R = [Q(0)] * (n + 1)
            sum_stop = [Q(0)] * (n + 1)

            def expand(i, v):
                W = Q((1 << b) * (3 ** v), 1 << i)
                j = n - i
                lo, hi = W * u, W * (u + 1)
                wt = Q(1, 1 << i)
                L_cur = exact_real_interval_L(lo, hi, j)
                if i == n or W < w_min:
                    if i < n:
                        for k in range(n + 1):
                            z = k - v
                            l_val = L_cur[z] if 0 <= z <= j else Q(0)
                            p_val = Q(comb(j, z), 1 << j) if 0 <= z <= j else Q(0)
                            sum_stop[k] += wt * (l_val - p_val)
                    return
                L_even = exact_real_interval_L(lo * Q(1, 2), hi * Q(1, 2), j - 1)
                L_odd = exact_real_interval_L(lo * Q(3, 2), hi * Q(3, 2), j - 1)
                for k in range(n + 1):
                    z = k - v
                    c0 = L_cur[z] if 0 <= z <= j else Q(0)
                    ce = L_even[z] if 0 <= z <= j - 1 else Q(0)
                    co = L_odd[z - 1] if 0 <= z - 1 <= j - 1 else Q(0)
                    R_u = c0 - Q(1, 2) * ce - Q(1, 2) * co
                    sum_R[k] += wt * R_u
                expand(i + 1, v)
                expand(i + 1, v + 1)

            expand(0, 0)
            for k in range(n + 1):
                assert P_u[k] - p_n[k] == sum_R[k] + sum_stop[k]

    # Exact §3 Vandermonde convolution & exponent hierarchy check
    for eps in (Q(1, 10), Q(1, 4), Q(1, 2), Q(3, 4)):
        assert Q(0) < Q(1) - eps < Q(1) - eps * Q(1, 4) < Q(1) - eps * Q(1, 8) < Q(1)
    n_v, i_v, m_v = 30, 11, 4
    for k_v in range(n_v + 1):
        for y_v in range(m_v + 1):
            lhs = sum(
                Q(comb(i_v, v), 1 << i_v)
                * (Q(comb(n_v - i_v - 1 - m_v, k_v - v - 1 - y_v), 1 << (n_v - i_v - 1 - m_v))
                   if 0 <= k_v - v - 1 - y_v <= n_v - i_v - 1 - m_v else Q(0))
                for v in range(i_v + 1)
            )
            rhs = (Q(comb(n_v - 1 - m_v, k_v - 1 - y_v), 1 << (n_v - 1 - m_v))
                   if 0 <= k_v - 1 - y_v <= n_v - 1 - m_v else Q(0))
            assert lhs == rhs
    print("[1B] Exact Q(0) stopping-cut telescoping & §3 Vandermonde identities PASS")

    # 1C. Gap Markov Chain trit-vanishing (§2 line 86), shift < 2*3^{y+1}, & Delta(y,d) L1 decay
    for m in range(1, 8):
        for x0 in range(3 * (1 << m)):
            # Extract parity word and gap representation
            word = []
            z = x0
            for _ in range(m):
                word.append(z & 1)
                z = (3 * z + 1) >> 1 if (z & 1) else (z >> 1)
            y = sum(word)
            assert 0 <= z < 2 * (3 ** (y + 1))
            if y >= 1:
                ones = [idx for idx, bit in enumerate(word) if bit == 1]
                a_lead = ones[0]
                gaps = [ones[r + 1] - ones[r] for r in range(y - 1)] + [m - ones[-1]]
                assert a_lead + sum(gaps) == m
                assert Q(1, 1 << a_lead) * Q(1, 1 << sum(gaps)) == Q(1, 1 << m)
                mod = 3 ** (y + 1)
                # Test that ANY initial lift x0 + 3*h gives the exact same residue mod 3^{y+1}
                inv2_mod3 = pow(2, -1, 3)
                c_after_lead = ((x0 % 3) * pow(inv2_mod3, a_lead, 3)) % 3
                for h_lift in (0, 1, 2, 7, 19):
                    state = (c_after_lead + 3 * h_lift) % mod
                    for g_len in gaps:
                        inv2_g = pow(2, -g_len, mod)
                        state = ((3 * state + 1) * inv2_g) % mod
                    assert state == z % mod

    l1_deltas = []
    for m in range(1, 13):
        views = [w2055_ideal(m, a) for a in range(3)]
        keys = set().union(*views)
        l1 = sum(
            abs(Q(views[2][key], 1 << m) - Q(views[0][key] + views[1][key] + views[2][key], 3 << m))
            for key in keys
        )
        l1_deltas.append(l1)
    assert l1_deltas[:6] == [Q(4, 3), Q(4, 3), Q(7, 6), Q(1), Q(19, 24), Q(2, 3)]
    for idx in range(1, len(l1_deltas) - 1):
        assert l1_deltas[idx] > l1_deltas[idx + 1]
    # Finite word-entropy vs ternary-modulus crossover at m = 20:
    for m_even in range(2, 20, 2):
        assert comb(m_even, m_even // 2) < 3 ** (m_even // 2 + 1)
    assert comb(20, 10) == 184756 > 177147 == 3 ** 11
    print(f"[1C] Gap Markov chain trit-vanishing & Delta L1 decay PASS "
          f"(m=1: {l1_deltas[0]} -> m=12: {l1_deltas[-1]} = {fmt_q(l1_deltas[-1])}; "
          f"central word-count crossover at m=20: 184756 > 177147)")

    # 1D. Pre-contraction decay, 2-adic 3n-1 mirror identity, & 3 sharp breakdown regimes
    mid_errs = []
    for b in (4, 6, 8, 10):
        n = (3 * b) // 2
        mat_p = block_count_matrix(b, n, evolve_plus)
        mat_m = block_count_matrix(b, n, evolve_minus)
        ep = rel_l1_from_matrix(mat_p, b, n)
        em = rel_l1_from_matrix(mat_m, b, n)
        mid_errs.append(ep[n // 2])
        # Exact 2-adic mirror identity: K_n^-(x) == K_n^+((-x) mod 2^n)
        total_u = 1 << (n - b)
        for u in range(total_u):
            u_mirror = total_u - 1 - u
            for k in range(n + 1):
                assert abs(mat_m[u][k] - mat_p[u_mirror][k]) <= 1
                if k > n - b:
                    assert mat_m[u][k] == mat_p[u_mirror][k]
        assert ep[n // 2] == em[n // 2]
        # Breakdown 1: k = 0 exact closed-form relative L1 error = 2*(1 - 2^{-(n-b)})
        assert ep[0] == Q(2 * (total_u - 1), total_u)

    assert mid_errs == [Q(1, 5), Q(4, 21), Q(19, 168), Q(6221, 102960)]
    for idx in range(len(mid_errs) - 1):
        assert mid_errs[idx] > mid_errs[idx + 1]

    # Breakdown 2: Branch-contraction coalescence even when n < b/mu AND 2^b * p_n(k) >> 1
    b_bc, n_bc = 10, 18
    mat_bc = block_count_matrix(b_bc, n_bc, evolve_plus)
    errs_bc = rel_l1_from_matrix(mat_bc, b_bc, n_bc)
    for k_chk in (1, 2):
        pk = Q(comb(n_bc, k_chk), 1 << n_bc)
        if (1 << b_bc) * pk < 1:
            assert errs_bc[k_chk] >= Q(2) * (Q(1) - (1 << b_bc) * pk)
    # At k = 4: E[hits] = 765/64 > 11, yet W(18, 4) = 81/256 < 1 => 106/256 blocks empty!
    mean_hits_k4 = Q(1 << b_bc) * Q(comb(n_bc, 4), 1 << n_bc)
    W_k4 = Q((1 << b_bc) * (3 ** 4), 1 << n_bc)
    zeros_k4 = sum(1 for u in range(1 << (n_bc - b_bc)) if mat_bc[u][4] == 0)
    assert mean_hits_k4 == Q(765, 64) > Q(11)
    assert W_k4 == Q(81, 256) < Q(1)
    assert zeros_k4 == 106
    assert errs_bc[4] == Q(95711, 97920) > Q(97, 100)
    # Verify all 48 hits in max-hit block U = 59 coalesce onto T^18(x) == 19
    u59_terminals = [
        evolve_plus((59 << b_bc) + r, n_bc)[1]
        for r in range(1 << b_bc)
        if evolve_plus((59 << b_bc) + r, n_bc)[0] == 4
    ]
    assert len(u59_terminals) == 48 and set(u59_terminals) == {19}
    # Crossing W > 1 at k = 6 (W = 729/256 > 1): empty blocks drop to 0!
    W_k6 = Q((1 << b_bc) * (3 ** 6), 1 << n_bc)
    zeros_k6 = sum(1 for u in range(1 << (n_bc - b_bc)) if mat_bc[u][6] == 0)
    assert W_k6 == Q(729, 256) > Q(1) and zeros_k6 == 0
    assert errs_bc[6] == Q(44853, 198016) < Q(1, 4)

    # Breakdown 3: Crossing global contraction n > b/mu at central mode k = n//2 (b = 3)
    e_b3_n5 = rel_l1_from_matrix(block_count_matrix(3, 5, evolve_plus), 3, 5)[2]
    e_b3_n15 = rel_l1_from_matrix(block_count_matrix(3, 15, evolve_plus), 3, 15)[7]
    e_b3_n17_m = rel_l1_from_matrix(block_count_matrix(3, 17, evolve_minus), 3, 17)[8]
    assert e_b3_n5 == Q(1, 2) < Q(1) < e_b3_n15 == Q(13473209, 13178880)
    assert e_b3_n17_m == Q(629055, 622336) > Q(1)
    print(f"[1D] Boundary & beyond-contraction kill tests PASS: "
          f"pre-contraction={mid_errs[-1]}, branch-coalescence(10,18,k=4)={errs_bc[4]} "
          f"(48 hits -> z=19), post-contraction(3,15,k=7)={e_b3_n15}")


# ============================================================================
# SUITE 2: W1982 (TK536 / N4753) — Terminal Cuts, Sharp Eq. (1), & 3n-1 Control
# ============================================================================

def terminal_cut(depth):
    sites = {2}
    for _ in range(depth):
        parents = {2 * x for x in sites}
        parents.update((2 * x - 1) // 3 for x in sites if x % 3 == 2)
        sites = {x for x in parents if x > 2}
    return sites


@lru_cache(None)
def history_plus(x):
    if x <= 2:
        return (x,)
    return (x,) + history_plus(T_plus(x))


def first_hit(path, targets):
    """Return index of first visit in targets, or None (zero-float sentinel)."""
    for idx, val in enumerate(path):
        if val in targets:
            return idx
    return None


def run_suite_w1982():
    print("=== SUITE 2: W1982 (TK536 / N4753) ===")

    # 2A. Exact zero-float replay of W1982 checks
    # Verify 1 has zero external predecessors outside {1, 2} under T_+
    ext_parents_of_1 = [x for x in range(3, 100) if T_plus(x) == 1]
    assert ext_parents_of_1 == []
    assert terminal_cut(1) == {4} and terminal_cut(2) == {8} and terminal_cut(3) == {5, 16}

    roots = []
    for r in range(3, 30, 6):
        v = ((1 << (r + 1)) - 1) // 3
        assert (2 ** (r + 1)) % 9 == 7 and v % 3 == 2
        cr = terminal_cut(r)
        assert v in cr and (1 << (r + 1)) in cr
        assert T_plus(v) == (1 << r)
        roots.append(v)
    assert roots == [5, 341, 21845, 1398101, 89478485]
    assert all(len(set(history_plus(x)) & set(roots)) == 1 for x in roots)

    clock_tests = hits = misses = 0
    for r in (3, 9):
        v = ((1 << (r + 1)) - 1) // 3
        other = terminal_cut(r) - {v}
        for x in range((1 << (r + 1)) + 1, (1 << (r + 1)) + 8193):
            path = history_plus(x)
            tau = len(path) - 1
            a = first_hit(path, {v})
            b = first_hit(path, other)
            assert (a is None) != (b is None)
            hit_time = a if a is not None else b
            assert hit_time + r == tau
            if a is not None:
                hits += 1
            else:
                misses += 1
            for t in {r, tau - 1, tau, tau + 1, tau + 20}:
                lhs = int(tau <= t)
                rhs_a = int(a is not None and a <= t - r)
                rhs_b = int(b is not None and b <= t - r)
                assert lhs == rhs_a + rhs_b
                clock_tests += 1
    assert hits > 0 and misses > 0

    for c1, c2 in product(range(3), repeat=2):
        dx = int(c1 == 1) - int(c2 == 1)
        dy = int(c1 == 2) - int(c2 == 2)
        assert dx * dy <= 0
        assert abs(dx + dy) == abs(dx) + abs(dy) - 2 * int({c1, c2} == {1, 2})
        assert (dx + dy) ** 2 == dx * dx + dy * dy + 2 * dx * dy
    print(f"[2A] W1982 exact zero-float replay PASS: roots={roots}, "
          f"clock_tests={clock_tests}, hits={hits}, misses={misses}")

    # 2B. Sharp threshold kill test on Eq. (1): FAILS at n = 2^r, HOLDS for ALL n > 2^r!
    for r in range(1, 8):
        cr = terminal_cut(r)
        assert max(cr) == (1 << (r + 1))
        # Boundary failure at n = 2^r, t = r: tau(2^r) = r - 1 <= r, but orbit misses C_r!
        path_boundary = history_plus(1 << r)
        tau_b = len(path_boundary) - 1
        assert tau_b == r - 1
        assert first_hit(path_boundary, cr) is None
        assert int(tau_b <= r) == 1 != 0  # Eq. (1) fails at n = 2^r!
        # Sharp validity for EVERY n in [2^r + 1, 2^(r+2)] (including 2^r < n <= 2^(r+1))
        for n_val in range((1 << r) + 1, (1 << (r + 2)) + 1):
            p = history_plus(n_val)
            tau_n = len(p) - 1
            h_idx = first_hit(p, cr)
            assert h_idx is not None and h_idx + r == tau_n
            assert len([idx for idx, z in enumerate(p) if z in cr]) == 1
    print("[2B] Sharp Eq. (1) threshold n > 2^r (sharpening n > 2^(r+1), failing at n = 2^r) PASS")

    # 2C. Shell densities pi_3 > pi_9 > pi_15 > 0 & 3n-1 multi-cycle variation analogy
    v3, v9, v15 = roots[0], roots[1], roots[2]
    n_shell = 1 << 14
    c3 = c9 = c15 = 0
    for x in range(n_shell + 1, 2 * n_shell + 1):
        orb = set(history_plus(x))
        h3, h9, h15 = int(v3 in orb), int(v9 in orb), int(v15 in orb)
        assert h3 + h9 + h15 <= 1
        c3 += h3
        c9 += h9
        c15 += h15
    pi3_hat, pi9_hat, pi15_hat = Q(c3, n_shell), Q(c9, n_shell), Q(c15, n_shell)
    assert (pi3_hat, pi9_hat, pi15_hat) == (Q(1921, 2048), Q(593, 16384), Q(1, 2048))
    assert Q(1) > pi3_hat > pi9_hat > pi15_hat > Q(0)
    assert pi3_hat + pi9_hat + pi15_hat < Q(1)

    # 3n-1 multi-cycle comparison on [3, 4096]: disjoint cycle entry behaves identically in Eq. (186)
    cyc1 = {1}
    cyc5 = {5, 7, 10}
    cyc17 = {17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}
    labels_minus = {}
    for x in range(3, 4097):
        z = x
        for _ in range(500):
            if z in cyc1:
                labels_minus[x] = 1
                break
            if z in cyc5:
                labels_minus[x] = 2
                break
            if z in cyc17:
                labels_minus[x] = 3
                break
            z = T_minus(z)
        assert x in labels_minus
    # Separating cyc1 (color +) vs cyc5 union cyc17 (color -) has g^0 == 1 => |Delta g^0| == 0
    # while |Delta g^+| == |Delta g^-| == 1 on cross-basin steps!
    cross_transitions = 0
    for x in range(3, 4096):
        g_plus_x = int(labels_minus[x] == 1)
        g_plus_y = int(labels_minus[x + 1] == 1)
        g_minus_x = int(labels_minus[x] in (2, 3))
        g_minus_y = int(labels_minus[x + 1] in (2, 3))
        dg_plus = g_plus_y - g_plus_x
        dg_minus = g_minus_y - g_minus_x
        dg_full = (g_plus_y + g_minus_y) - (g_plus_x + g_minus_x)
        cross = int((g_plus_x and g_minus_y) or (g_minus_x and g_plus_y))
        assert dg_full == 0
        assert abs(dg_full) == abs(dg_plus) + abs(dg_minus) - 2 * cross
        cross_transitions += cross
    assert cross_transitions > 0
    print(f"[2C] Shell densities (pi3={pi3_hat}, pi9={pi9_hat}, pi15={pi15_hat}) "
          f"& 3n-1 multi-cycle cancellation ({cross_transitions} cross-basin steps) PASS")


# ============================================================================
# SUITE 3: W1705 (TK437 / N4080 / N4353) — Certificates, N=3 Strengthening, & 3n-1 Cycles
# ============================================================================

def w1705_old_winner():
    scale = 10 ** 10
    total = aligned = 0
    for u in range(1, 257):
        if u % 3 == 2:
            continue
        upper = isqrt((scale ** 2) // (u ** 3)) + 1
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
    assert Q(total, scale) + Q(1, 8) < Q("1.952")
    assert Q(aligned, scale) + Q(1, 8) < Q(".416")
    assert (Q(".416") / 4 + Q("1.952") / 8) ** 2 < Q(1, 8)
    assert Q(".3535") ** 2 < Q(1, 8) and Q(".0894") ** 2 < Q(1, 125)
    assert Q(".3535") * Q(8, 7) + Q(".0894") > Q("1.952") / 4


def w1705_constants_and_tightened_taylor():
    B, P = Q(".303"), Q(".8")
    a1, a2, g, eta = Q(".005"), Q(".31"), Q(".08"), Q(".005")
    a, lam, cap = a1 + a2, Q(".999"), Q("2.9")
    H = B * (1 + a + g * (lam ** -300))
    assert Q(3, 4) * (Q(14, 22) ** 2) > B
    assert lam * H > a + eta + g * (lam ** -300)
    assert P / B + g * (lam ** -300) / H < cap
    assert cap * (lam ** 1999) < 1

    # Original W1705 Taylor check: sum_{k=0}^{10} 1.065^k / k! > 2.9
    term = s_orig = Q(1)
    for idx in range(1, 11):
        term *= Q("1.065") / idx
        s_orig += term
    assert s_orig > cap

    # Referee tightened pure-Q Taylor check:
    # Since -ln(0.999) > 0.001, ln(2.9) < 1.065 alone leaves a 5e-7 gap to ln(2.9/0.999) < 1.066.
    # Certify directly in Q that sum_{k=0}^{10} 1.066^k / k! > 2.9 / 0.999 = 2900 / 999!
    term_tight = s_tight = Q(1)
    for idx in range(1, 11):
        term_tight *= Q("1.066") / idx
        s_tight += term_tight
    assert s_tight > cap / lam == Q(2900, 999)

    assert (Q(".001") - Q("1.066") / 2000) / 2 > Q(1, 4300)
    assert (Q(".0006") - Q("1.066") / 2000) / 2 > Q(1, 31000)
    assert 2 * a2 < 1 and 2 * g / (1 - Q(4, 9)) < 1 and 2 * eta < 1
    assert g * (Q(105211889663, 33639086703) ** 2) * Q(4, 3) > Q("1.043")
    assert sum(Q(1, j * j) for j in range(2, 101, 3)) + Q(1, 100) < a2 * (1 + Q(1, 16) + Q(1, 9))
    assert (1 - a2 / 4) * Q(1, 16) / (1 - Q(1, 4096)) < a2 - Q(1, 4)
    assert a2 * Q(4, 3) * Q(16, 15) < 1
    assert (a1 + g) * (Q(4, 3) * Q(16, 15) + Q(4, 3) * Q(16, 9)) < 1
    assert eta * Q(4, 3) * Q(16, 15) < 1
    return H, s_tight


def w1705_one_step_and_shifted():
    for y in range(1, 3000, 2):
        if y % 3 == 0:
            continue
        b = 1 if y % 3 == 2 else 2
        t = ((y << b) - 1) // 3
        assert (t % 3 == 2) == (y % 9 in (4, 8))
        for j in range(9):
            assert odd_step_plus(t) == (y, b + 2 * j)
            t = 4 * t + 1

    hits = 0
    for u in range(1, 4097):
        z, k, f = u, 0, 0
        for _ in range(17):
            if z & 1:
                v, rem = divmod((z + 1) << k, 3 ** k)
                if not rem and v % 2 == 0:
                    v -= 1
                    assert (v << f) <= u < ((v + 1) << f)
                    hits += 1
                k += 1
            else:
                f += 1
            z = T_plus(z)
    assert hits > 0
    return hits


def w1705_pair(N):
    assert N >= 3  # Strengthened from N >= 4 to exact sharp threshold N >= 3!
    y = 2 * (3 ** N) - 1
    z, E, reverse = y, 0, []
    for i in range(N, 0, -1):
        q = next(d for d in (3, 7, 9, 15) if (z << d) % 27 == 7)
        assert (q == 7) == (i == N)
        z = ((z << q) - 1) // 3
        assert z % 9 == 2
        E += q
        reverse.append(q)
    low = z
    peak_start = (3 << N) - 1
    q = E - N + 1
    high = ((peak_start << q) - 1) // 3
    Z = 1 << (E + 1)
    assert y < Z - (Z >> N) < high < low < Z
    assert (high >> (E + 1 - N)) == (low >> (E + 1 - N)) == (1 << N) - 1
    assert ((low - high) << N) < low
    for start, word in ((low, reverse[::-1]), (high, [q] + [1] * (N - 1))):
        z_cur, steps, cost = start, 0, 0
        for i, expected in enumerate(word, 1):
            z_cur, a = odd_step_plus(z_cur)
            assert a == expected
            if start == high:
                assert z_cur % 3 == 2 and (i == 1 or a == 1)
            steps += a
            if i < N:
                nxt, _ = odd_step_plus(z_cur)
                cost += int(z_cur % 3 == 2 and nxt % 9 in (4, 8))
            else:
                cost += int(z_cur % 3 == 2)
        assert (z_cur, steps) == (y, E)
        assert cost == (2 if start == low else N)
    steps_to_1 = None
    if N == 10000:
        z_end = y
        for k_step in range(100000):
            if z_end == 1:
                steps_to_1 = k_step
                break
            z_end = T_plus(z_end)
        assert z_end == 1 and steps_to_1 == 76279
    return low, high, E, steps_to_1


def catalan_schedules(N):
    schedules = []

    def rec(i, prev_j, acc):
        if i == N:
            schedules.append(tuple(acc + [N]))
            return
        for j in range(max(i, prev_j), N + 1):
            rec(i + 1, j, acc + [j])

    rec(1, 0, [])
    assert len(schedules) == comb(2 * N, N) // (N + 1)
    return schedules


def run_suite_w1705():
    print("=== SUITE 3: W1705 (TK437 / N4080 / N4353) ===")

    # 3A & 3B. Exact replay + tightened pure-Q Taylor certificate + §4 potential shift check
    w1705_old_winner()
    H, s_tight = w1705_constants_and_tightened_taylor()
    shifted_hits = w1705_one_step_and_shifted()

    # Exact algebraic check of §4 Lyapunov potential step inequality on synthetic schedule data
    B, P = Q(".303"), Q(".8")
    a, g, eta, lam = Q(".315"), Q(".08"), Q(".005"), Q(".999")
    N_syn, d_max = 12, 5  # Test window with active displaced budgets up to d = 5 <= 300
    # Build positive weights W_0..W_N obeying B*W_{i-1} < M_i <= P*W_i and sum_d R_{i,d} <= D_i
    R_mat = [[Q(0)] * (d_max + 1) for _ in range(N_syn + 1)]
    W_arr = [Q(2) ** (N_syn - i) for i in range(N_syn + 1)]
    for i in range(1, N_syn + 1):
        # B * W_{i-1} = 0.303 * 2 * W_i = 0.606 W_i < M_i <= 0.8 W_i
        if i in (4, 9):
            M_i = W_arr[i] * Q(78, 100)
        else:
            M_i = W_arr[i] * Q(62, 100)
        D_i = W_arr[i] - M_i
        assert B * W_arr[i - 1] < M_i <= P * W_arr[i]
        for d in range(d_max + 1):
            R_mat[i][d] = D_i * Q(1, d_max + 2)
        assert sum(R_mat[i]) <= D_i

    def R_entry(idx, d):
        return R_mat[idx][d] if 1 <= idx <= N_syn and 0 <= d <= d_max else Q(0)

    Q_arr = [
        sum(
            (lam ** (t - d - 1)) * R_entry(i + t, d)
            for d in range(1, d_max + 1)
            for t in range(1, d + 1)
        )
        for i in range(N_syn + 1)
    ]
    assert Q_arr[N_syn] == Q(0)
    F_arr = [H * W_arr[i] + g * Q_arr[i] for i in range(N_syn + 1)]
    for i in range(1, N_syn + 1):
        # Exact §4 shift identity Eq. (123)
        lhs_q = Q_arr[i - 1]
        rhs_q = (
            lam * Q_arr[i]
            + sum((lam ** (-d)) * R_entry(i, d) for d in range(1, d_max + 1))
            - sum(R_entry(i + d, d) for d in range(1, d_max + 1))
        )
        assert lhs_q == rhs_q
        assert F_arr[i - 1] < Q("2.9") * F_arr[i]
        M_i = W_arr[i] * (Q(78, 100) if i in (4, 9) else Q(62, 100))
        D_i = W_arr[i] - M_i
        nonpass_cond = M_i <= a * D_i + g * sum(R_entry(i + d, d) for d in range(d_max + 1)) + eta * W_arr[i]
        if nonpass_cond:
            assert F_arr[i - 1] < lam * F_arr[i]
    print(f"[3A-3B] W1705 constants, tightened Taylor ({fmt_q(s_tight)} > {fmt_q(Q(2900, 999))}), "
          f"shifted_bounds ({shifted_hits}), & §4 Lyapunov shift identity PASS")

    # 3C. Sharp lower-threshold analysis (N=2 fails mod 27; N=3 ALREADY holds!) + replay to N=10000
    y_n2 = 2 * (3 ** 2) - 1
    assert y_n2 == 17 and y_n2 % 27 != 26
    assert [d for d in (3, 7, 9, 15) if (y_n2 << d) % 27 == 7] == []  # N=2 fails mod 27!

    low3, high3, E3, _ = w1705_pair(3)
    assert (low3, high3, E3) == (65856341, 64312661, 25)
    for n_val in [*range(4, 100), 10000]:
        _, _, E_n, steps_1 = w1705_pair(n_val)
        if n_val == 10000:
            assert (E_n, steps_1) == (89218, 76279)

    # Exhaustive Catalan schedule verification for N = 3, 4, 5 (5, 14, 42 schedules)
    for N_cat in (3, 4, 5):
        scheds = catalan_schedules(N_cat)
        low_c, high_c, _, _ = w1705_pair(N_cat)
        # Reconstruct odd sequences r_0..r_N on low_c and high_c
        odds_low, odds_high = [low_c], [high_c]
        for _ in range(N_cat):
            odds_low.append(odd_step_plus(odds_low[-1])[0])
            odds_high.append(odd_step_plus(odds_high[-1])[0])
        assert odds_low[-1] == odds_high[-1] == 2 * (3 ** N_cat) - 1

        # Check all Catalan schedules on high_c (B_*) and low_c (L):
        low_min_bound = N_cat
        low_achieved_two = False
        for sched in scheds:
            # 1) On B_*: for every i=1..N, r^*_i = odds_high[i] ≡ 2 (mod 3) and
            #    T^k(r^*_i) is odd for all 0 <= k <= j_i - i, so §5 forces pass at every i!
            for idx, j_obs in enumerate(sched, 1):
                h_age = j_obs - idx
                v_mid = odds_high[idx]
                assert v_mid % 3 == 2
                cur = v_mid
                for _ in range(h_age):
                    assert cur & 1
                    cur = T_plus(cur)
                assert cur == odds_high[j_obs] and (cur & 1)

            # 2) On L: in EVERY ordered schedule, j_N == N and j_{N-1} in {N-1, N},
            #    both of which are short observations (h in {0, 1}) forced to pass by §3!
            assert sched[-1] == N_cat and sched[-2] in (N_cat - 1, N_cat)
            if all(j_obs - idx <= 1 for idx, j_obs in enumerate(sched, 1)):
                short_score = 0
                for idx, j_obs in enumerate(sched, 1):
                    if j_obs == idx:
                        short_score += int(odds_low[idx] % 3 == 2)
                    else:
                        short_score += int(odds_low[j_obs] % 9 in (4, 8))
                low_min_bound = min(low_min_bound, short_score)
                if short_score == 2:
                    low_achieved_two = True
        assert low_min_bound == 2 and low_achieved_two
    print("[3C] Sharp N=3 strengthening (L=65856341, B_*=64312661, E=25; N=2 fails mod 27), "
          "N=4..99 & N=10000 (E=89218, 76279 steps to 1), & Catalan schedule audit PASS")

    # 3D. Sign-mirror 3n-1 5-cycle and 17-cycle kill test (middles ≡ 1 mod 3 under T_-)
    # Verify short-schedule rule on T_-: for odd y not div by 3, odd preimages of y under S_-
    # are t_s = 4^s t + (4^s - 1)//3 with t = (2^b y + 1)//3 (b=1 if y≡1 mod 3 else 2),
    # and (t ≡ 1 mod 3) <=> (y mod 9 in {1, 5}).
    for y_m in range(1, 1000, 2):
        if y_m % 3 == 0:
            continue
        b_m = 1 if y_m % 3 == 1 else 2
        t_m = ((y_m << b_m) + 1) // 3
        assert odd_step_minus(t_m) == (y_m, b_m)
        assert (t_m % 3 == 1) == (y_m % 9 in (1, 5))

    for name, c_start, period, exp_ratio in [
        ("5-cycle", 5, 2, Q(1, 2)),
        ("17-cycle", 17, 7, Q(4, 7)),
    ]:
        N_cyc = period * 10
        cur = c_start
        qs = []
        for _ in range(N_cyc):
            cur, q_step = odd_step_minus(cur)
            qs.append(q_step)
        assert cur == c_start
        c1_minus = int(qs[-1] % 2 == 1) + sum(
            int((qs[idx] % 2 == 1) and (qs[idx + 1] % 6 in (1, 2)))
            for idx in range(N_cyc - 1)
        )
        assert sum(qs) >= 2 * N_cyc - c1_minus
        if name == "5-cycle":
            assert sum(qs) == 2 * N_cyc - c1_minus == 30  # Exact equality on 5-cycle!
        ratio = Q(c1_minus, N_cyc)
        assert ratio == exp_ratio > Q(1, 2000)

    # Check all C_7 = 429 Catalan schedules on 1 period (N=7) of the 3n-1 17-cycle
    # [17 -> 25 -> 37 -> 55 -> 41 -> 61 -> 91 -> 17]:
    # 1) Verify the §4 Lyapunov step constant B = 0.303 ALSO holds for 3n-1 on the 17-cycle:
    #    every odd t >= 17 maps to middle T_-(t) = (3t-1)/2 ≡ 1 (mod 3) with (3/4)*(t/T_-(t))^2 > 1/3 > B!
    assert Q(3, 4) * (Q(2, 3) ** 2) == Q(1, 3) > Q(".303")
    cyc17_odds = [17]
    for _ in range(7):
        cyc17_odds.append(odd_step_minus(cyc17_odds[-1])[0])
    assert cyc17_odds == [17, 25, 37, 55, 41, 61, 91, 17]

    # 2) Precompute arrival A-test M^-(U) > 0.31 * D^-(U) for all (target, h) with 0 <= h <= 6
    def preimages_minus(target, steps, branches=4):
        cur = [target]
        for _ in range(steps):
            nxt = []
            for y_node in cur:
                if y_node % 3 == 0:
                    continue
                b_sh = 1 if y_node % 3 == 1 else 2
                t_node = ((y_node << b_sh) + 1) // 3
                for _ in range(branches):
                    if t_node > 1:
                        nxt.append(t_node)
                    t_node = 4 * t_node - 1
            cur = nxt
        return cur

    a_test_cache = {}
    for j_obs in range(1, 8):
        for h_age in range(j_obs):
            odds_u = preimages_minus(cyc17_odds[j_obs], h_age, branches=4)
            m_wt = d_wt = Q(0)
            for t_u in odds_u:
                unit = Q(16, 15) * Q(1, t_u * t_u)
                r3 = t_u % 3
                if r3 == 1:
                    m_wt += unit
                    d_wt += unit * Q(1, 4)
                elif r3 == 2:
                    m_wt += unit * Q(1, 4)
                    d_wt += unit
                else:
                    d_wt += unit * Q(5, 4)
            a_test_cache[j_obs, h_age] = m_wt > Q(".31") * d_wt

    # Notice even when observing EVERY position at 17 (j_i = 7, chosen so h=0 and h=1 both fail!),
    # 4 out of 7 positions (h in {2, 4, 5, 6}) pass the arrival A-test!
    assert [a_test_cache[7, h] for h in range(7)] == [False, False, True, False, True, True, True]
    min_a_passes_17 = min(
        sum(int(a_test_cache[j_obs, j_obs - idx]) for idx, j_obs in enumerate(sched, 1))
        for sched in catalan_schedules(7)
    )
    assert min_a_passes_17 >= 3 and Q(min_a_passes_17, 7) > Q(1, 2000)
    print(f"[3D] 3n-1 5-cycle (C1/N=1/2, sum(q)=2N-C1=30 tight!) & 17-cycle "
          f"(C1/N=4/7, min A-test passes across all 429 Catalan schedules = {min_a_passes_17}/7 >> 1/2000) PASS")


def verify_zero_floats_in_ast():
    """Programmatically verify that NO float literal or float() call exists in this module."""
    src = inspect.getsource(sys.modules[__name__])
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal {node.value} at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")
    print("[AST AUDIT] Zero float literals and zero float() calls verified across entire script!")


def main():
    verify_zero_floats_in_ast()
    run_suite_w2055()
    run_suite_w1982()
    run_suite_w1705()
    print("=== ALL WAVE-10 EXACT-ARITHMETIC KILL TESTS PASSED (EXIT 0) ===")


if __name__ == "__main__":
    main()
