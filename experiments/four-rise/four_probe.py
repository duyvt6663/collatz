"""At an odd start test the exact inverse residue across four full rises."""
def test(s):
    if any(x <= 0 or int(x) != x for x in s.values):
        return False
    w = list(s.parity)
    if not (0 in w and 1 in w):
        return False
    for i, h in enumerate(w):
        if h == 0 or w[i-1]:
            continue
        z = (w[i:]+w[:i])*5
        j = k = 0
        cuts = []
        for r in range(4):
            while z[j]:
                j += 1
                k += 1
            cuts.append((k, j-k))
            if r < 3:
                while not z[j]:
                    j += 1
        mod = 1 << j
        prev, residue = 1, 0
        for a, e in cuts:
            cur = pow(2, a, mod) * pow(3, -a, mod) % mod
            residue += (cur-prev) << e
            prev = cur
        if (int(s.values[i])-residue) % mod:
            return False
    return True
