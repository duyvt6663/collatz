"""Matched climbs, no restarts. All counts use exact integer comparisons."""
from collections import Counter

RULES = ((3, 1), (3, -1), (5, 1))
K = 18
B = 1 << K
H = 64


def step(v, p, sign):
    return (p*v + sign)//2 if v & 1 else v//2


def launches(p, sign):
    # One complete parity period. Index by the actual parity history.
    deck = {}
    for x in range(B, 2*B):
        v, code, low = x, 0, 2*B
        for _ in range(K):
            code = 2*code + (v & 1)
            v = step(v, p, sign)
            low = min(low, v)
        assert code not in deck
        deck[code] = (x, v, low > x)
    assert len(deck) == B
    return deck


def follow(x, y, p, sign):
    """Continue from time K. Keep following even after a return for endpoint data."""
    v = y
    odds = changes = 0
    prior = None
    low = y
    offset = 0
    data = Counter()
    for i in range(1, 4*H + 1):
        odd = v & 1
        if i <= H and odd:
            offset = p*offset + (1 << (i-1))
        odds += odd
        changes += prior is not None and prior != odd
        prior = odd
        v = step(v, p, sign)
        low = min(low, v)
        if i == H:
            # Affine identity cross-check, including the sign of the additive term.
            scale = p**odds
            assert (v << H) == y*scale + sign*offset
            up = v > y
            safe = low > x
            if safe:
                assert up == (odds >= (41 if p == 3 else 28))
            data['up'] = up
            data['equal'] = v == y
            data['slope_up'] = scale > 1 << H
            data['different'] = up != (scale > 1 << H)
            data['different_surviving'] = safe and up != (scale > 1 << H)
            data['up_surviving'] = safe and up
            data['gain8_surviving'] = safe and v >= y << 8
            if changes == H//2:
                data['same_d'] = 1
                data['same_d_up'] = up
                data['same_d_surviving'] = safe
            if changes == H//2 and odds == H//2:
                data['same_da'] = 1
                data['same_da_up'] = up
                data['same_da_surviving'] = safe
            data['odd_total'] = odds
            data['change_total'] = changes
        if i in (H, 2*H, 4*H):
            data[f'alive_{i}'] = low > x
    return data


def main():
    decks = [launches(*rule) for rule in RULES]
    sets = [{w for w, (_, _, ok) in d.items() if ok} for d in decks]
    common = set.intersection(*sets)
    print('all/qualified/common', B, list(map(len, sets)), len(common))
    growing = []
    for (p, sign), deck in zip(RULES, decks):
        cutoff = 41 if p == 3 else 28
        assert H == 64
        assert (p*B+1)**(cutoff-1) < (B**(cutoff-1) << H)
        assert (p*B-1)**cutoff > (B**cutoff << H)
        growing.append(set())
        stats = Counter()
        for word in sorted(common):
            x, y, ok = deck[word]
            assert ok
            result = follow(x, y, p, sign)
            if result['up']:
                growing[-1].add(word)
            stats.update(result)
        print(p, sign, 'distinct launch values', len({deck[w][1] for w in common}))
        for name in sorted(stats):
            print(name, stats[name])
    print('matched up patterns in rule order (1=gain)')
    patterns = Counter(tuple(int(w in g) for g in growing) for w in common)
    print(sorted(patterns.items()))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
