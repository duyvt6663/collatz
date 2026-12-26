#!/usr/bin/env python3
"""A side test for sec25_check.py: does the test of the first part of Lemma 25.4 on real populations depend on the rule (25.7)?

Usage: python3 sec25_rule_probe.py

The exact rule is changed in a copy of the program, and only the population test is run with it. A weaker rule (a larger factor
in place of 4) must make the test fail. A change of D_g must not, because D_g enters only the sum over the groups.
"""
import importlib.util, os, sys, tempfile
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
RULE = "return d >= Dg and 4 * 2 ** ((d - Dg) // 4) * theta >= lam"
DG = "def Dg_of(D, g): return D + g + 4 * bl(g)"
VARIANTS = [
    ("the rule as printed", None, None, False),
    ("the factor 4 of the rule changed to 8", RULE, RULE.replace("and 4 *", "and 8 *"), True),
    ("the factor 4 of the rule changed to 16", RULE, RULE.replace("and 4 *", "and 16 *"), True),
    ("D_g replaced by D", DG, "def Dg_of(D, g): return D", False),
]

if __name__ == "__main__":
    sys.path.insert(0, HERE); src = open(os.path.join(HERE, "sec25_check.py")).read(); bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        for k, (what, old, new, must_fail) in enumerate(VARIANTS):
            text = src
            if old is not None: assert src.count(old) == 1; text = src.replace(old, new)
            path = os.path.join(tmp, f"variant{k}.py"); open(path, "w").write(text)
            spec = importlib.util.spec_from_file_location(f"variant{k}", path); mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod); tally = defaultdict(int); failed = False
            try:
                for t in (12, 30):
                    for (X, ell) in ((4096, 12), (4096, 9), (3000, 12), (2048, 6), (4096, 7)):
                        for D in (2, 3, 4): mod.lemma254_population(t, X, ell, D, tally)
            except AssertionError: failed = True
            ok = failed == must_fail; bad += not ok
            print(f"{what}: the population test {'fails' if failed else 'passes'} "
                  f"({tally['pops']} populations completed, {tally['disc']} discarded integers); {'as expected' if ok else 'NOT EXPECTED'}")
    print("the population test depends on the rule as expected" if not bad else "unexpected result")
    sys.exit(1 if bad else 0)
