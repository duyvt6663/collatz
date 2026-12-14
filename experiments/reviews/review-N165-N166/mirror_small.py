# Sign test, small cases: for 3x+1 and the 3x-1 mirror, look for paths with
# multiplier 3^a/2^n >= 1 whose start exceeds the endpoint (impossible for 3x+1).
# (a) all paths; (b) paths that never enter a cycle (endpoint not on a cycle).
CYC = {+1: {1, 2}, -1: {1, 5, 7, 10, 17, 25, 37, 55, 82, 41, 61, 91, 136, 68, 34}}
for sgn in (+1, -1):
    allh = 0; off = []; worst = 0
    for x0 in range(1, 20001):
        x, a = x0, 0
        for n in range(1, 301):
            if x % 2: x = (3 * x + sgn) // 2; a += 1
            else: x //= 2
            if 3 ** a >= 2 ** n and x < x0:
                allh += 1
                if x not in CYC[sgn]:
                    off.append((x0, n, x)); worst = max(worst, x0 / x)
    print('3x%+d: multiplier>=1 and start>end (starts<=20000, n<=300): all %d, endpoint off the cycles %d, max start/end there %.4f, e.g. %s'
          % (sgn, allh, len(off), worst, off[:4]))
