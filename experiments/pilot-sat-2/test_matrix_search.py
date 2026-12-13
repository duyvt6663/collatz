#!/usr/bin/env python3
"""Regression tests for the matrix-product/Z3 symbolic helper code."""
import random, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from matrix_search import (_product_terms, identity, matmul,
                           check_affine_certificate, affine_eval_word)

rng = random.Random(20261213)

def direct_product(word, mats, d):
    M = identity(d)
    for a in word:
        M = matmul(M, mats[a])
    return M

def term_value(term, mats):
    x = 1
    for a, i, j in term:
        x *= mats[a][i][j]
    return x

for d in (1, 2, 3):
    for length in range(0, 6):
        for _ in range(100):
            mats = {a: [[rng.randrange(0, 4) for _ in range(d)]
                        for _ in range(d)] for a in ("0", "1")}
            word = "".join(rng.choice("01") for _ in range(length))
            expected = direct_product(word, mats, d)
            for i in range(d):
                for j in range(d):
                    got = sum(term_value(t, mats)
                              for t in _product_terms(word, d, i, j))
                    assert got == expected[i][j], (d, word, i, j, got, expected)

# Composition must be right-to-left for affine maps.
mats = {"0": [[2, 1], [0, 3]], "1": [[1, 2], [1, 0]]}
consts = {"0": [4, 5], "1": [6, 7]}
x = [8, 9]
x1 = affine_eval_word("01", mats, consts, 2, x)
manual = [sum(mats["0"][i][j] * (sum(mats["1"][j][k] * x[k]
           for k in range(2)) + consts["1"][j]) for j in range(2))
          + consts["0"][i] for i in range(2)]
assert x1 == manual, (x1, manual)

# A valid certificate must pass; changing one constant down must fail.
system = {"alphabet": ["0", "1"], "rules": [["111", "1101"], ["00", "0"], ["11", "1"]],
          "dimension": 2, "entry_upper_bound": 1, "constant_upper_bound": 1}
m = {"0": [[1, 0], [0, 0]], "1": [[1, 1], [0, 1]]}
b = {"0": [1, 0], "1": [1, 1]}
ok = check_affine_certificate(system, m, b, sample_points=[(0, 0), (3, 4)])
assert ok["ok"], ok
bad_b = {"0": [0, 0], "1": [1, 1]}
bad = check_affine_certificate(system, m, bad_b, sample_points=[(0, 0)])
assert not bad["ok"], bad
print("ALL_TESTS_OK")
