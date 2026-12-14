def endpoint_residue(gw):
    k = len(gw); S = 0; D = 0
    for t in gw:
        D = 3*D + (1 << S); S += t
    m = 3**k
    return S, (D * pow(2, -S, m)) % m
