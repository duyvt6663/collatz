"""Exact-arithmetic verification suite for the restart-transfer gap theorems (N393 / N4214).

Standard library only, Python 3.10+, zero floating-point comparisons.
Verifies:
  1. Theorem 1A: Universal 6-adic rational periodic survivors X_* in Q cap (0,1) cap Z_(6)
     for all words ending in BA, and generalized phase law D_w * b_t = m_t * P_t + c_{t mod L}.
  2. Theorem 1B: 3n-1 sign-mirror dictionary (u=1 <-> 1-cycle, u=0 <-> 5-cycle, u <= -27)
     and exact Mirror Two-Date Theorem on negative-integer realizations.
  3. Theorems 2A & 2C: Finite-prefix validity of 27*W_t <= 21*m*X, the BackJump horizon
     ceiling (2*W_i*m <= W_t => 18*W_i <= 7*X => i <= t_*(0)), and post-settling carry collapse.
  4. Theorem 2B: Universal closed-form positive integers u_0^(C) realizing C+1 non-vacuously
     completed and permanently silenced restarts (BA)^C A^m B^2 for all C >= 1.
  5. Theorem 2D: Exact Narayana cylinder count N_B = N_{B-1} + N_{B-3} of k_0 mod 2^(B+2)
     achieving cumulative width W_N >= 2^B.
"""
from fractions import Fraction
from itertools import product
import math

assert __debug__


def mod_coprime(q: Fraction, mod: int) -> int:
    assert math.gcd(q.denominator, mod) == 1
    return (q.numerator * pow(q.denominator, -1, mod)) % mod


def verify_theorem_1a_rational_periodic(max_len: int = 11):
    """Verify Theorem 1A across all periodic words ending in BA up to length max_len."""
    count = 0
    violations_of_21mX = 0
    for L in range(2, max_len + 1):
        for pre in product('AB', repeat=L - 2):
            w = ''.join(pre) + 'BA'
            M, W, C = 1, 1, 0
            for ch in w:
                if ch == 'A':
                    M, W, C = 3 * M, 2 * W, 3 * C + W
                else:
                    M, W, C = 9 * M, 8 * W, 9 * C
            D = M - W
            assert D > 0 and math.gcd(D, 6) == 1
            X_star = Fraction(C, D)
            assert 0 < X_star < 1
            assert mod_coprime(X_star, 27) == 13

            orbit = [X_star]
            for ch in w:
                cur = orbit[-1]
                if ch == 'A':
                    assert mod_coprime(cur, 2) == 1
                    orbit.append((3 * cur - 1) / 2)
                else:
                    assert mod_coprime(cur, 8) == 0
                    orbit.append((9 * cur) / 8)
            assert orbit[-1] == X_star
            assert mod_coprime(orbit[-2], 18) == 9

            c_seq = [int(D * orbit[i]) for i in range(L)]
            assert all(0 < c < D for c in c_seq)

            # Trace Path reading and verify D * b_t = m_t * P_t + c_{t mod L}
            b, P = 13, 27
            assert (D * b - c_seq[0]) % P == 0
            m_t = (D * b - c_seq[0]) // P
            assert 1 <= m_t <= D - 1

            W_cur = 1
            saw_violation = False
            for t in range(max(3 * L, 18)):
                ch = w[t % L]
                width = 2 if ch == 'A' else 8
                factor = 3 if ch == 'A' else 9
                e = next(d for d in range(width) if (b + P * d) % width == (1 if ch == 'A' else 0))
                assert (m_t + D * e) % width == 0
                m_next = (m_t + D * e) // width
                assert 1 <= m_next <= D - 1

                v = b + P * e
                b_next = (3 * v - 1) // 2 if ch == 'A' else (9 * v) // 8
                P_next = factor * P
                assert D * b_next == m_next * P_next + c_seq[(t + 1) % L]

                is_jump = 24 * abs(b_next * P - b * P_next) >= P * P_next
                if is_jump and Fraction(27 * W_cur, 1) > 21 * 1 * X_star:
                    saw_violation = True
                b, P, m_t = b_next, P_next, m_next
                W_cur *= width

            assert saw_violation  # Rational X_* in (0,1) ALWAYS violates 27*W_t <= 21*m*X_*!
            violations_of_21mX += 1
            count += 1
    print(f"[Theorem 1A] {count} rational 6-adic periodic words verified "
          f"(all violate 27*W_t <= 21*m*X_* and obey exact phase law).")


def verify_theorem_1b_mirror_two_dates(length: int = 12):
    """Verify 3n-1 mirror cycles at u=1, u=0 and exact Mirror Two-Date Theorem on u <= -27."""
    # 1. u = 1 <-> n = 4(1)-5 = -1 (m = 1 fixed point of 3m-1), follows A^inf
    assert (3 * 1 - 1) // 2 == 1
    # 2. u = 0 <-> n = 4(0)-5 = -5 (m = 5 -> 7 -> 10 -> 5 cycle of 3m-1, block 110 = B^inf)
    assert (9 * 0) // 8 == 0
    m5 = 5
    for p in (1, 1, 0):
        m5 = (3 * m5 - 1) // 2 if p else m5 // 2
    assert m5 == 5
    # 3. u = -9 (k = -1) gives X = -14 == 2 (mod 8), terminating at step 0
    assert ((3 * (-9) - 1) // 2) % 8 == 2

    # 4. Exhaustive check on all 2^length words for negative realizations u_neg <= -27 (Y >= 41)
    checked = 0
    mirror_crossings = 0
    both_visible = [0, 0]
    for letters in product('AB', repeat=length):
        w = ''.join(letters)
        b, P, k_pos, W = 13, 27, 0, 1
        for ch in w:
            width = 2 if ch == 'A' else 8
            z = next(d for d in range(width) if (b + P * d) % width == (1 if ch == 'A' else 0))
            k_pos += W * z
            W *= width
            v = b + P * z
            b, P = ((3 * v - 1) // 2, 3 * P) if ch == 'A' else (9 * (v // 8), 9 * P)

        k_neg = k_pos - W
        u_neg = 9 + 18 * k_neg
        X_neg = (3 * u_neg - 1) // 2
        Y = -X_neg
        assert u_neg % 18 == 9 and Y >= 41

        x_seq, W_seq, P_seq = [X_neg], [1], [27]
        full_w = list(w)
        for ch in w:
            cur = x_seq[-1]
            if ch == 'A':
                assert cur % 2 == 1
                x_seq.append((3 * cur - 1) // 2)
                W_seq.append(W_seq[-1] * 2)
                P_seq.append(P_seq[-1] * 3)
            else:
                assert cur % 8 == 0
                x_seq.append((9 * cur) // 8)
                W_seq.append(W_seq[-1] * 8)
                P_seq.append(P_seq[-1] * 9)
        for _ in range(24):
            cur = x_seq[-1]
            if cur % 2 == 1:
                full_w.append('A')
                x_seq.append((3 * cur - 1) // 2)
                W_seq.append(W_seq[-1] * 2)
                P_seq.append(P_seq[-1] * 3)
            elif cur % 8 == 0:
                full_w.append('B')
                x_seq.append((9 * cur) // 8)
                W_seq.append(W_seq[-1] * 8)
                P_seq.append(P_seq[-1] * 9)
            else:
                break

        # Verify exact mirror orbit sandwich: P_t*(Y-1) <= 27*W_t*(y_t-1) and 27*W_t*(y_t+1) <= P_t*(Y+1)
        for xt, Wt, Pt in zip(x_seq, W_seq, P_seq):
            yt = -xt
            assert Pt * (Y - 1) <= 27 * Wt * (yt - 1)
            assert 27 * Wt * (yt + 1) <= Pt * (Y + 1)

        w_str = ''.join(full_w)
        for d in [0] + [i for i in range(2, len(w_str)) if w_str[i - 2:i] == 'BA']:
            assert x_seq[d] % 27 == 13
            m = P_seq[d] // 27
            Q = [v // m for v in P_seq[d:]]
            B = [v % q for v, q in zip(x_seq[d:], Q)]
            big = [24 * abs(B[i + 1] * Q[i] - B[i] * Q[i + 1]) >= Q[i] * Q[i + 1]
                   for i in range(len(B) - 1)]

            for j, is_jump in enumerate(big):
                if is_jump:
                    assert 27 * W_seq[d + j] <= 21 * m * (Y + 1)

            # Exact Mirror Two-Date crossing: 27*W_{t_*} <= 12*m*(Y-1) < 27*W_{t_*+1}
            crossing = next((t for t in range(d + 1, len(w_str) + 1)
                             if 27 * W_seq[t] > 12 * m * (Y - 1)), None)
            if crossing is not None:
                t_star = crossing - 1
                assert big[t_star - d]  # Guaranteed jump at t_*!
                assert not any(big[t_star + 2 - d:])  # Guaranteed quiet from t_* + 2 onward!
                mirror_crossings += 1
                if crossing < len(w_str):
                    both_visible[1 if big[t_star + 1 - d] else 0] += 1
        checked += 1
    assert both_visible[0] > 0 and both_visible[1] > 0
    print(f"[Theorem 1B] {checked} negative-integer (3m-1 mirror) orbits verified: "
          f"{mirror_crossings} exact mirror two-date crossings (last-at-first={both_visible[0]}, "
          f"last-at-second={both_visible[1]}).")


def verify_theorems_2a_2c_ceiling_and_collapse(length: int = 13):
    """Verify Theorems 2A & 2C: zero violations on finite prefixes, BackJump ceiling i <= t_*(0),
    and post-settling carry collapse."""
    words_checked = 0
    backjump_activations = 0
    carry_collapses = 0
    for letters in product('AB', repeat=length):
        w = ''.join(letters)
        b, P, k0, W = 13, 27, 0, 1
        for ch in w:
            width = 2 if ch == 'A' else 8
            z = next(d for d in range(width) if (b + P * d) % width == (1 if ch == 'A' else 0))
            k0 += W * z
            W *= width
            v = b + P * z
            b, P = ((3 * v - 1) // 2, 3 * P) if ch == 'A' else (9 * (v // 8), 9 * P)

        u0 = 9 + 18 * k0
        X0 = 13 + 27 * k0
        x_seq, W_seq, P_seq = [X0], [1], [27]
        full_w = list(w)
        for ch in w:
            cur = x_seq[-1]
            odd = ch == 'A'
            x_seq.append((3 * cur - 1) // 2 if odd else (9 * cur) // 8)
            W_seq.append(W_seq[-1] * (2 if odd else 8))
            P_seq.append(P_seq[-1] * (3 if odd else 9))
        for _ in range(20):
            cur = x_seq[-1]
            if cur % 2 == 1:
                full_w.append('A')
                x_seq.append((3 * cur - 1) // 2)
                W_seq.append(W_seq[-1] * 2)
                P_seq.append(P_seq[-1] * 3)
            elif cur % 8 == 0:
                full_w.append('B')
                x_seq.append((9 * cur) // 8)
                W_seq.append(W_seq[-1] * 8)
                P_seq.append(P_seq[-1] * 9)
            else:
                break

        w_str = ''.join(full_w)
        N = len(w_str)
        t_star_0 = next((t - 1 for t in range(1, N + 1) if 27 * W_seq[t] > 12 * (X0 - 1)), None)
        restarts = [0] + [i for i in range(2, N) if w_str[i - 2:i] == 'BA']
        m_map = {d: P_seq[d] // 27 for d in restarts}

        for d in restarts:
            m = m_map[d]
            Q = [v // m for v in P_seq[d:]]
            B = [v % q for v, q in zip(x_seq[d:], Q)]
            big = [24 * abs(B[i + 1] * Q[i] - B[i] * Q[i + 1]) >= Q[i] * Q[i + 1]
                   for i in range(len(B) - 1)]
            for j, is_jump in enumerate(big):
                t = d + j
                if not is_jump:
                    continue
                # Meta-Theorem 2A: 27*W_t <= 21*m*X0 ALWAYS holds
                assert 27 * W_seq[t] <= 21 * m * X0
                # Theorem 2C: ANY BackJump lookback i with P_i >= 113 and W_t / W_i >= 2*m
                # must satisfy 18*W_i <= 7*X0 and i <= t_*(0)!
                for i in range(2, t + 1):
                    if P_seq[i] >= 113 and W_seq[t] >= 2 * m * W_seq[i]:
                        assert 18 * W_seq[i] <= 7 * X0
                        if t_star_0 is not None:
                            assert i <= t_star_0
                        backjump_activations += 1

        # Verify post-settling carry collapse for all t with 27*W_t > X0
        for t in range(N + 1):
            if 27 * W_seq[t] > X0:
                assert x_seq[t] < P_seq[t]
                active_r = [d for d in restarts if d <= t]
                for idx_a, da in enumerate(active_r):
                    ma = m_map[da]
                    for db in active_r[idx_a + 1:]:
                        mb = m_map[db]
                        qa = P_seq[t] // ma
                        qb = P_seq[t] // mb
                        base_a = x_seq[t] % qa
                        base_b = x_seq[t] % qb
                        c_ab = (base_a - base_b) // qb
                        assert base_a == base_b + qb * c_ab
                        assert c_ab == (mb * x_seq[t]) // P_seq[t] - (mb // ma) * ((ma * x_seq[t]) // P_seq[t])
                        carry_collapses += 1
        words_checked += 1
    assert backjump_activations > 0 and carry_collapses > 0
    print(f"[Theorems 2A & 2C] {words_checked} trajectories verified: "
          f"0 violations of 27*W_t <= 21*m*X, {backjump_activations} BackJump activations "
          f"(all <= t_*(0)), {carry_collapses} post-settling carry collapses.")


def hensel_dlog_base2_mod_3pow(target: int, E: int) -> int:
    assert target % 3 != 0
    m_mod = 0 if (target % 3 == 1) else 1
    period = 2
    for k in range(2, E + 1):
        pk = 3 ** k
        for step in range(3):
            cand = m_mod + step * period
            if pow(2, cand, pk) == target % pk:
                m_mod = cand
                break
        else:
            raise AssertionError("Primitive root lift failed")
        period *= 3
    return m_mod


def verify_theorem_2b_unbounded_completed_restarts(max_C_algebraic: int = 10):
    """Verify Theorem 2B: closed-form positive integers realizing C+1 completed & silenced restarts."""
    # Check small natural witness u = 8,750,205 (C = 3, i.e., 4 completed crossings!)
    u_small = 8_750_205
    assert u_small % 18 == 9
    X_s = (3 * u_small - 1) // 2
    xs, Ws, Ps = [X_s], [1], [27]
    ws = []
    while True:
        cur = xs[-1]
        if cur & 1:
            ws.append('A')
            xs.append((3 * cur - 1) >> 1)
            Ws.append(Ws[-1] << 1)
            Ps.append(Ps[-1] * 3)
        elif (cur & 7) == 0:
            ws.append('B')
            xs.append((9 * cur) >> 3)
            Ws.append(Ws[-1] << 3)
            Ps.append(Ps[-1] * 9)
        else:
            break
    w_small = ''.join(ws)
    restarts_s = [0] + [i for i in range(2, len(w_small)) if w_small[i - 2:i] == 'BA']
    comp_s = [d for d in restarts_s if 12 * (Ps[d] // 27) * (X_s - 1) < 27 * Ws[-1]]
    assert len(comp_s) == 4  # d = 0, 3, 5, 11 all complete their two-date crossings!

    # Verify closed-form family (BA)^C A^{m(C)} B^2 for C = 1..max_C_algebraic, with full replay for C = 1, 2
    for C in range(1, max_C_algebraic + 1):
        b0, P0, k_pre, W_pre = 13, 27, 0, 1
        for ch in 'BA' * C:
            w = 2 if ch == 'A' else 8
            e = next(d for d in range(w) if (b0 + P0 * d) % w == (1 if ch == 'A' else 0))
            k_pre += W_pre * e
            W_pre *= w
            v = b0 + P0 * e
            b0, P0 = ((3 * v - 1) // 2, 3 * P0) if ch == 'A' else (9 * (v // 8), 9 * P0)

        beta0 = (b0 - 1) // 3
        E = 3 * C + 2
        mod3 = 3 ** E
        target = (beta0 * pow(23, -1, mod3)) % mod3
        assert target % 3 == 2
        m_mod = hensel_dlog_base2_mod_3pow(target, E)
        assert m_mod % 2 == 1
        period = 2 * (3 ** (E - 1))
        t = (((5 - m_mod) // 2) * pow(3 ** (E - 1), -1, 8)) % 8
        m = m_mod + period * t

        assert m >= 5 and m % 16 == 5
        assert (23 * pow(2, m, mod3) - beta0) % mod3 == 0
        assert (1 + 69 * pow(3, m, 64)) % 64 == 0

        if C <= 2:
            # Full big-integer replay!
            h = (23 * (1 << m) - beta0) // mod3
            k0 = k_pre + W_pre * h
            u0 = 9 + 18 * k0
            X0 = 13 + 27 * k0
            x, W, P = X0, 1, 27
            restarts = [(0, 1)]
            for idx in range(2 * C):
                if idx % 2 == 0:
                    assert (x & 7) == 0
                    x = (9 * x) >> 3
                    W <<= 3
                    P *= 9
                else:
                    assert (x & 1) == 1
                    x = (3 * x - 1) >> 1
                    W <<= 1
                    P *= 3
                    restarts.append((idx + 1, P // 27))
            assert x == 1 + 69 * (1 << m)
            x = 1 + 69 * (3 ** m)
            W <<= m
            for _ in range(2):
                assert (x & 7) == 0
                x = (9 * x) >> 3
                W <<= 3
            for _, mr in restarts:
                assert 12 * mr * (X0 - 1) < 27 * W
                assert 21 * mr * X0 < 27 * W
    print(f"[Theorem 2B] Closed-form unbounded multi-restart family verified for C=1..{max_C_algebraic} "
          f"(full bigint replay for C=1,2 and 24-bit natural 4-crossing witness u={u_small}).")


def verify_theorem_2d_narayana_measure(max_B: int = 16):
    """Verify Theorem 2D: exact count of k_0 in [0, 2^(B+2)) achieving W_N >= 2^B
    equals N_B where N_0=4, N_1=5, N_2=7 and N_B = N_{B-1} + N_{B-3}."""
    nar = [4, 5, 7]
    for B in range(3, max_B + 1):
        nar.append(nar[-1] + nar[-3])

    for B in range(max_B + 1):
        mod = 1 << (B + 2)
        target_W = 1 << B
        surv = 0
        for k in range(mod):
            x = 13 + 27 * k
            W = 1
            while W < target_W:
                if x & 1:
                    x = (3 * x - 1) >> 1
                    W <<= 1
                elif (x & 7) == 0:
                    x = (9 * x) >> 3
                    W <<= 3
                else:
                    break
            if W >= target_W:
                surv += 1
        assert surv == nar[B], f"Mismatch at B={B}: got {surv}, expected {nar[B]}"
    print(f"[Theorem 2D] Exact Narayana 2-adic cylinder measure N_B / 2^(B+2) verified for B=0..{max_B} "
          f"(N_{max_B} = {nar[max_B]} / {1 << (max_B + 2)}).")


if __name__ == '__main__':
    verify_theorem_1a_rational_periodic(11)
    verify_theorem_1b_mirror_two_dates(12)
    verify_theorems_2a_2c_ceiling_and_collapse(13)
    verify_theorem_2b_unbounded_completed_restarts(10)
    verify_theorem_2d_narayana_measure(15)
    print("ALL RESTART-GAP VERIFICATIONS PASSED.")
