"""Rational-cycle controls. For a cyclic word (a_1..a_K), sum = L, the cycle of x -> (3x+1)/2^a
has x_0 = N_0/(2^L - 3^K), N_0 = sum_j 3^(K-1-j) 2^(A_j). It is a genuine integer cycle of
3x+d, d = (2^L-3^K)/g, with elements N_i/g. Every 2-adic and real constraint holds.
We report low fraction and mean(M/x) for balanced, near-balanced and random words, and the
identity M ~= (K/(3D)) * mean(M/x) (D = L ln2 - K ln3)."""
import math, random
from fractions import Fraction as F
from math import gcd

def balanced(L, K):
    A = [ (j*L)//K for j in range(K+1)]  # A_j = floor(jL/K): word a_j = A_{j+1}-A_j
    return [A[j+1]-A[j] for j in range(K)]

def cycle_elems(word):
    """Numerators N_i = den * x_i: an integer cycle of n -> (3n + den)/2^a."""
    K = len(word); L = sum(word)
    den = 2**L - 3**K
    N = 0; A = 0
    for a in word:            # N_0 = sum 3^(K-1-j) 2^(A_j), Horner
        N = 3*N + 2**A
        A += a
    Ns = [N]
    for a in word[:-1]:
        nxt, r = divmod(3*Ns[-1] + den, 2**a)
        assert r == 0 and nxt % 2 == 1
        Ns.append(nxt)
    assert (3*Ns[-1] + den) == Ns[0]*2**word[-1]
    return Ns, den

def stats(word):
    Ns, den = cycle_elems(word)
    K = len(word); L = sum(word)
    Nm = min(Ns)
    low = sum(1 for n in Ns if n < 2*Nm)/K
    mean = sum(Nm/n for n in Ns)/K   # Python int/int true division is correctly rounded
    D = L*math.log(2) - K*math.log(3)
    return dict(K=K, L=L, low=low, mean=mean, Mfloat=Nm/den, pred=K/(3*D)*mean,
                integral=all(n % den == 0 for n in Ns))

rng = random.Random(7)
def random_word(L, K):
    cuts = sorted(rng.sample(range(1, L), K-1))
    parts = [b-a for a, b in zip([0]+cuts, cuts+[L])]
    return parts

def perturb(word, swaps):
    w = list(word)
    for _ in range(swaps):
        i = rng.randrange(len(w)); j = rng.randrange(len(w))
        if w[i] > 1:
            w[i] -= 1; w[j] += 1
    return w

if __name__ == '__main__':
    for L, K in ((8, 5), (65, 41), (485, 306), (24727, 15601)):
        s = stats(balanced(L, K))
        print(f"balanced {L}/{K}: low={s['low']:.3f} mean(M/x)={s['mean']:.5f} M={s['Mfloat']:.4e} (K/3D)*mean={s['pred']:.4e} integer-for-3x+1={s['integral']}")
    for L, K in ((65, 41), (485, 306)):
        for sw in (1, 3, 10, 30):
            ss = [stats(perturb(balanced(L, K), sw)) for _ in range(20)]
            print(f"near-balanced {L}/{K} swaps={sw}: median low={sorted(s['low'] for s in ss)[10]:.3f} median mean={sorted(s['mean'] for s in ss)[10]:.4f} median M={sorted(s['Mfloat'] for s in ss)[10]:.3e}")
        ss = [stats(random_word(L, K)) for _ in range(200)]
        print(f"random {L}/{K}: median low={sorted(s['low'] for s in ss)[100]:.3f} max low={max(s['low'] for s in ss):.3f} median mean={sorted(s['mean'] for s in ss)[100]:.4f} median M={sorted(s['Mfloat'] for s in ss)[100]:.3e} integral={sum(s['integral'] for s in ss)}")
    # P/Q balanced object, analytically: M ~ A*G*2^60
    P, Q = 217976794617, 137528045312
    from cycles import ln_bounds
    l2, u2 = ln_bounds(2); l3, u3 = ln_bounds(3)
    d = float(P*l2 - Q*u3)   # exact rational lower bound, then display
    print('P/Q balanced: scaled minimum ~ (Q/(3 delta))*(1/(2 ln2))/2^60 =', Q/(3*d)/(2*math.log(2))/2**60)
