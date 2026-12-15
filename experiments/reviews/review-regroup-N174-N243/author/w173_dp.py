m = {0: 0}
for j in range(1, 45):
    nxt = {}
    for a, u in m.items():
        for bit in (0, 1):
            v = 3**bit * u + bit * 2**(j-1)
            if v < 8 * 2**j:
                nxt[a+bit] = min(v, nxt.get(a+bit, v))
    m = nxt
    if j in (32, 44):
        assert max(m) == {32: 20, 44: 27}[j]
