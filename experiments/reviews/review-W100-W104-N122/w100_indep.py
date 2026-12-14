"""Independent check of W100's criterion (and its mirror form) on finite endpoints.
Direct definition: a start at depth n 'stays optimal' if it and every forward iterate are winners
(best odd count to X in the remaining number of steps).  Compared with the mark test.
3n+1: mark at depth d iff b_d=1 and min(M_{d-1}) != 2 mod 3; staying start = min(M_n).
3n-1: the identity flips sign (y - z = -(h/4) sum(1/h_j - 1/H_j)), so the test uses the LARGEST
winner and residue 1 mod 3.  Also verifies W100's exact identity with Fractions."""
from fractions import Fraction as Q
from tree import T, layers

def run(sign, Xmax=512, depth=22):
    bad_pairs = 0; pairs = 0; ident = 0
    for X in range(1, Xmax+1):
        L = layers(X, depth, sign)
        C = [max(l.values()) for l in L]
        M = [{y for y, c in l.items() if c == C[d]} for d, l in enumerate(L)]
        pick = min if sign == 1 else max
        res = 2 if sign == 1 else 1
        marked = False
        z = Q(X); h = [Q(X)]
        for n in range(1, depth+1):
            b = C[n] - C[n-1]
            assert b in (0, 1)
            mark = b == 1 and pick(M[n-1]) % 3 != res
            Dn = 2*pick(M[n-1]) - 3**b*pick(M[n]) - sign*b
            assert (sign*Dn < 0) == mark   # W100's defect sign test (mirror: sign flipped)
            marked |= mark
            z = (2*z - sign*b) / 3**b
            h.append(Q(2**n * X, 3**C[n]))
            # direct definition
            stay = [y for y in M[n] if all(_it(y, j, sign) in M[n-j] for j in range(1, n+1))]
            assert (not marked) == bool(stay), (X, n)
            if stay:
                assert stay == [pick(M[n])] and z == stay[0]
            else:
                assert z.denominator != 1 or z != pick(M[n])
            assert (z.denominator == 1) == (not marked)
            # exact identity for every winner
            for y in M[n]:
                s = Q(0); a = C[n]; w = y
                for j in range(n, 0, -1):       # date with j steps to go
                    H = Q(2**j * X, 3**a)
                    s += 1/h[j] - 1/H
                    a -= w & 1; w = T(w, sign)
                assert y - z == sign * h[n] / 4 * s
                ident += 1
            pairs += 1; bad_pairs += marked
    return pairs, bad_pairs, ident

_cache = {}
def _it(y, j, sign):
    for _ in range(j):
        y = T(y, sign)
    return y

if __name__ == "__main__":
    for sign in (1, -1):
        print("sign", sign, "pairs, incompatible pairs, identities checked:", run(sign))
