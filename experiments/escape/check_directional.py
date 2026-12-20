"""Directional separation calculation for Comparison.md. Run with assertions enabled."""
if not __debug__:
    raise SystemExit("Run without -O for integer checks.")
B = 1 << 31
N = 79470
A = (75235, 47468)
D = (50508, 31867)
assert abs(A[0] * D[1] - A[1] * D[0]) == 1
assert N < min(2 * A[0], 2 * D[0], A[0] + D[0])
# R = 2^75235/3^47468; S = 3^31867/2^50508.
R = (1 << A[0], 3**A[1])
S = (3**D[1], 1 << D[0])
assert all(n > d for n, d in [R, S])
RS = (R[0] * S[0], R[1] * S[1])
unit = 1 << 26

def correction(J):
    """Round each odd-input contribution upward independently on a dyadic grid."""
    assert 0 < J <= 2 * N < 3 * B
    U = unit // 4
    p = 1
    while p.bit_length() <= J:
        # k starts at zero. p=3^k, 2^i <= p M and i<J.
        # Retain 48 leading bits. Upper numerator and lower denominator
        # ensure the rounding is always conservative.
        shift = max(0, p.bit_length() - 48)
        lo = p >> shift
        hi = lo + int(shift > 0)
        k_bound = hi * (3 * B) // (3 * B - 2 * N)
        i = min(J - 1 - shift, k_bound.bit_length() - 1)
        U += 1 + (((unit << i) - 1) // (3 * lo))
        p *= 3
    # All omitted terms have total at most 2^(J-2)/p <= 1/4.
    return U

def certify(J, ratio):
    num, den = ratio
    U = correction(J)
    assert U * den < unit * B * (num - den)
    print('J =', J, 'U numerator =', U, 'unit =', unit,
          'gap numerator rounded down =', (unit * B * (num - den)) // den, flush=True)

if __name__ == '__main__':
    certify(N + A[0], R)
    certify(N, S)
    certify(2 * N, RS)
    # Same-length disagreement has multiplier ratio at least 3.
    assert 2 * N < 6 * B
