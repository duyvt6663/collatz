"""Rational interval checks for LongTriggerSupport and ReturnPowers (1)."""
from fractions import Fraction as Q

P = Q(630929, 10**6)
Q0 = Q(63092375, 10**8)
WIDTH = Q("31.00006")
SLACK = Q(1, 10**10)


def ln(x):
    """Atanh series with a geometric remainder, rounded outwards."""
    assert Q(1, 3) <= x <= 3
    z = (x-1)/(x+1)
    z2 = z*z
    term, value = z, Q(0)
    for j in range(48):
        value += 2*term/(2*j+1)
        term *= z2
    err = 2*abs(term)/(97*(1-z2))
    m = 10**22
    return Q(int((value-err)*m)-1, m), Q(int((value+err)*m)+1, m)


def constants():
    t0, t1 = ln(Q(2))
    u0, u1 = ln(Q(3))
    lo, hi = u0/t1, u1/t0
    d0, d1 = 1-P*hi, 1-P*lo
    r0, r1 = 1-Q0*hi, 1-Q0*lo
    gamma = ln(Q(63, 37))[0]/u1
    a = Q(16, 47)
    assert 10**6*d0 > 1 and d1 < Q(12, 10**7)
    assert d1*107000 < Q(129, 1000)
    assert 31+47*d1 < WIDTH
    assert 47*(1-Q0) < 107000*31*(P-Q0)
    assert (gamma-a)*(r0-d1)-d1 > Q(4, 10**9)
    assert 2**569 < 3**359
    # The coefficient on h decreases with Delta, r and ln R, and
    # increases with gamma. ln(.37) is negative.
    for R, target in ((Q("1.022002"), Q(".073484")),
                      (Q("1.00990165"), Q(".074786"))):
        g = 1+ln(Q(".37"))[0]/t0+gamma-ln(R)[1]/(20*t0)
        saving = (g-(gamma-a)*d1-a*r1)*47/WIDTH-17*SLACK
        assert saving > target
        print("R", float(R), "saving >", int(saving*10**10)/10**10)
    # Verify the largest integral p from the sufficient open condition.
    h0 = (P*ln(P)[0]+(1-P)*ln(1-P)[0])/t0
    h1 = (P*ln(P)[1]+(1-P)*ln(1-P)[1])/t1
    assert (41901-2)*d1 < 1+h0
    assert (41902-2)*d0 > 1+h1


def select(bits, h):
    n = len(bits)
    counts = [0]
    for b in bits:
        counts.append(counts[-1]+b)
    assert all(10**6*counts[j] > 630929*j for j in range(1, n+1))
    scores = [10**8*k-63092375*j for j, k in enumerate(counts)]
    # Last occurrence of a minimum, computed independently by a suffix scan.
    last = list(range(n+1))
    for j in reversed(range(n)):
        if scores[last[j+1]] <= scores[j]:
            last[j] = last[j+1]
    i = G = W = 0
    for m in range(47):
        assert 525*i <= 36907625*m*h
        e = i+h
        assert e <= n
        assert all(scores[j] > scores[i] for j in range(i+1, e+1))
        W += counts[e]-counts[i]
        i = last[e]
        assert all(scores[j] >= scores[i] for j in range(e, i+1))
        G += i-e
    assert i == 47*h+G
    assert 63092900*47*h+525*G <= 10**8*W
    return G


def replay():
    # Synthetic admissible words, not a trajectory-height assertion.
    gaps = []
    for h in (1, 2, 7, 18, 33, 59):
        for k in (1, 9, 40, 90):
            bits = [1]*(k*h)
            for j in range(k*h+1, 400*h+1):
                bits.append(630929*j//10**6 - 630929*(j-1)//10**6)
            gaps.append(select(bits+[1]*(47*h), h))
            bits = ([1]*(2*k*h)+[0]*(k*h))*50
            gaps.append(select(bits, h))
    assert max(gaps) > 0
    print(len(gaps), "selections,", sum(gaps), "skipped positions")


if __name__ == "__main__":
    constants()
    replay()
