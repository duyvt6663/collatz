#!/usr/bin/env python3
"""Exact arithmetic helpers for the W09 mirror-descent experiment.

Maps (shortcut form):
    U_+(x) = x/2 if x even, (3x+1)/2 if x odd    (3n+1)
    U_-(x) = x/2 if x even, (3x-1)/2 if x odd    (3n-1)

The W06 forward (binary) test and backward (ternary) test are both functions of
residue classes.  For candidates above 2^71 the tests are exact at depth <= 20;
this module builds the residue maps and provides exact integer helpers.

All integer arithmetic uses Python ints.
"""
from collections import Counter
from typing import Dict, Tuple

DEPTHS = (8, 12, 16, 20)
FULL_DEPTH = 20


def U(x: int, sign: int) -> int:
    """Shortcut map. sign=+1 is 3n+1; sign=-1 is 3n-1."""
    if x % 2 == 0:
        return x // 2
    return (3 * x + sign) // 2


def forward_first_depth_by_word(S: int = FULL_DEPTH) -> Tuple[Dict[int, int], int]:
    """Return (counts by first-forward-descent depth, survivor count).

    For a candidate m > 2^71, the first S shortcut values are (3^k m + c)/2^s
    with |c| < 2^71, hence the sign of U^s(m)-m is the sign of 3^k-2^s.
    Therefore the binary classes surviving depth S are exactly the parity words
    all of whose prefixes obey 3^k > 2^s.  Counts here are over the full
    2^S residue classes; a first failure at depth s extends to 2^(S-s) classes.
    """
    live = {0: 1}          # k -> number of prefixes with no descent yet
    first = Counter()      # first descent depth -> number of full classes
    for s in range(1, S + 1):
        nxt: Dict[int, int] = {}
        for k, count in live.items():
            for kk in (k, k + 1):
                if 3 ** kk > 2 ** s:
                    nxt[kk] = nxt.get(kk, 0) + count
                else:
                    first[s] += count * 2 ** (S - s)
        live = nxt
    return dict(sorted(first.items())), sum(live.values())


def forward_depth_map(S: int = FULL_DEPTH, sign: int = 1):
    """Exact first forward-descent map on odd residue classes modulo 2^S.

    Index i=(a-1)//2 for the odd class a mod 2^S.  The byte value is the first
    depth 1..S at which the actual shortcut-map iterate is below the starting
    value, or 255 if no such depth occurs through S.  The representative used
    is (2^71 + a), which is in the class and above the W06 exactness bound for
    S <= 20.  Even start classes are omitted because a least counterexample m
    is necessarily odd.

    Returns (modulus, bytearray length 2^(S-1), counts including key None).
    """
    if S > FULL_DEPTH:
        raise ValueError("representative exactness is only set up for S <= 20")
    M2 = 1 << S
    depth = bytearray(1 << (S - 1))
    counts = Counter()
    for a in range(1, M2, 2):
        d = forward_first_depth((1 << 71) + a, sign, S)
        depth[(a - 1) // 2] = 255 if d is None else d
        counts[d] += 1
    return M2, depth, dict(sorted(counts.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))


def reverse_depth_map(S: int = FULL_DEPTH, sign: int = 1):
    """Build the exact W06 backward-filter class map modulo 3^K.

    Reverse moves from x are 2x and (2x-sign)/3 (the latter when integral).
    After s moves, k of them divisions, the reverse value is
        sign=+1: (2^s m - c)/3^k
        sign=-1: (2^s m + c)/3^k
    where c starts at 0 and updates as c -> 2c, or c -> 2c+3^k on a division.
    At the first prefix with 2^s < 3^k the value is below m.  The word kills the
    two residue lifts (mod 3^(k+1)) whose endpoint is not divisible by 3; the
    third lift is a dead end of the backward search because the endpoint is a
    multiple of 3.  m itself must be coprime to 3.

    Returns (modulus, depth_map, first_descent_class_counts, crossing_word_count).
    depth_map[r] is:
        0        ineligible because 3 | m (and m != 0 in the residue class)
        1..S     first reverse-descent depth
        255      no reverse descent to depth S
    Counts are exact class counts modulo 3^K.
    """
    kmax = max(
        k for s in range(1, S + 1)
        for k in [next(k for k in range(s + 1) if 3 ** k > 2 ** s)]
    )
    M = 3 ** (kmax + 1)
    depth = bytearray([255]) * M
    # Multiples of 3 are not admissible candidates for the minimal-counterexample test.
    depth[0::3] = b"\x00" * len(range(0, M, 3))
    stack = [(0, 0, 0)]  # (s, k, c)
    crossing_words = 0
    for_counts = Counter()
    while stack:
        s, k, c = stack.pop()
        if s == S:
            continue
        for s2, k2, c2 in ((s + 1, k, 2 * c), (s + 1, k + 1, 2 * c + 3 ** k)):
            if 2 ** s2 < 3 ** k2:
                crossing_words += 1
                for_counts[s2] += 1
                q, q1 = 3 ** k2, 3 ** (k2 + 1)
                # Integrality class mod q = 3^k.
                base = ((-c2 if sign < 0 else c2) * pow(2, -s2, q1)) % q
                # The one lift whose endpoint is divisible by 3 is kept.
                keep = ((-c2 if sign < 0 else c2) * pow(2, -s2, q1)) % q1
                for t in range(3):
                    dead = base + t * q
                    if dead == keep:
                        continue
                    for r in range(dead, M, q1):
                        if depth[r] == 255:
                            depth[r] = s2
            else:
                stack.append((s2, k2, c2))
    return M, depth, dict(sorted(for_counts.items())), crossing_words


def reverse_first_depth(n: int, sign: int, S: int = FULL_DEPTH):
    """Exact first reverse-descent depth for one integer (>2^71 for W06 exactness)."""
    layer = {n}
    for d in range(1, S + 1):
        nxt = set()
        for x in layer:
            if x % 3 == 0:
                # Only doubling preimages follow, all multiples of 3.
                continue
            children = [2 * x]
            num = 2 * x - sign
            if num > 0 and num % 3 == 0:
                children.append(num // 3)
            for y in children:
                if y < n:
                    if y % 3 != 0:
                        return d
                    # If y is a multiple of 3, only doublings follow; its
                    # descendants stay multiples of 3 and cannot kill n.
                    continue
                nxt.add(y)
        layer = nxt
    return None


def basin(n: int, sign: int):
    """Basin minimum for a positive integer under the shortcut map.

    3n+1: 1.  3n-1: one of 1, 5, 17 (the known positive cycles).
    Returns None for an unresolved orbit in this finite experiment.
    """
    steps = 0
    while True:
        if n == 1:
            return 1
        if sign < 0 and n in (5, 17):
            return n
        n = U(n, sign)
        steps += 1
        if steps > 1_000_000:
            return None


def forward_first_depth(n: int, sign: int, S: int = FULL_DEPTH):
    """Exact first forward-descent depth (None if no descent through depth S)."""
    x = n
    for d in range(1, S + 1):
        x = U(x, sign)
        if x < n:
            return d
    return None
