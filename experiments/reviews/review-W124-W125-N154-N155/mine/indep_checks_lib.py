#!/usr/bin/env python3
"""Independent referee checks for W124/N154 and W125/N155 (both signs).
sign=+1: Collatz shortcut T(x)=(3x+1)/2 or x/2.  sign=-1: mirror (3x-1)/2 or x/2.
Everything is exact integer/rational arithmetic; rivals found by inverse search are re-verified forward."""
import random, sys, math
from fractions import Fraction as F
from collections import defaultdict

def T(x, s):
    return (3*x+s)//2 if x & 1 else x//2

def preds(y, s):
    out = [2*y]
    if (2*y - s) % 3 == 0:
        u = (2*y - s)//3
        if u > 0 and u & 1:
            out.append(u)
    return out

def fwd(y, k, s):
    """state after k steps and odd count"""
    a = 0
    for _ in range(k):
        a += y & 1
        y = T(y, s)
    return y, a

def path(w, n, s):
    xs = [w]
    for _ in range(n):
        xs.append(T(xs[-1], s))
    return xs

def rival_layers(xs, e, s, depth):
    """layers[d] = {y: odd count} for first-meeting rivals of length d ending at xs[e]."""
    alt = [p for p in preds(xs[e], s) if p != xs[e-1]]
    layers = {}
    if not alt:
        return layers
    v = alt[0]
    cur = {v: v & 1}
    for d in range(1, depth+1):
        layers[d] = cur
        nxt = {}
        for y, a in cur.items():
            for p in preds(y, s):
                nxt[p] = a + (p & 1)
        cur = nxt
    return layers

def verify_rival(y, d, xs, e, s, a):
    z, c = fwd(y, d, s)
    assert z == xs[e] and c == a
    assert fwd(y, d-1, s)[0] != xs[e-1]


def A(xs, i, e):
    return sum(x & 1 for x in xs[i:e])
