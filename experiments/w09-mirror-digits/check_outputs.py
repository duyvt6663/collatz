#!/usr/bin/env python3
"""Exact consistency checks over the generated out/ CSV tables.

These checks use Python integers only.  They do not recompute orbits (that is
verify.py's job); they check that every aggregate table covers exactly the same
population totals and that derived support tables agree with their sources.
"""
from collections import Counter, defaultdict
import csv


def rows(path):
    with open(path, newline="") as f:
        return list(csv.DictReader(f))


def main():
    min_rows = rows("out/min_counts.csv")
    basin = {(r["map"], r["basin"]): int(r["count"]) for r in min_rows}
    assert sum(basin.values()) == 19_999_998
    print("PASS sum(min_counts) =", sum(basin.values()))

    step = Counter()
    for r in rows("out/step_hist.csv"):
        step[(r["map"], r["basin"])] += int(r["count"])
    assert dict(step) == basin, (dict(step), basin)
    print("PASS step_hist totals equal min_counts for all 4 populations:", dict(step))

    support = {(r["map"], r["basin"]): r
               for r in rows("out/parity16_support_summary.csv")}
    word = Counter()
    for r in rows("out/parity16_counts.csv"):
        word[(r["map"], r["basin"])] += int(r["count"])
    for k, total in basin.items():
        r = support[k]
        assert word[k] == int(r["starts_with_16bit_word"])
        assert word[k] + int(r["starts_with_first_step_lt_16"]) == total
    print("PASS parity word totals + no-word totals equal basin counts for all 4 populations")

    res = rows("out/m_residue_joint.csv")
    assert len(res) == 240
    chk = Counter()
    for r in res:
        chk[(r["population"], int(r["a"]), int(r["b"]))] += int(r["count"])
    for (pop, a, b), c in chk.items():
        expected = basin[tuple(pop.split("|"))]
        assert c == expected, (pop, a, b, c, expected)
    print("PASS all 60 (a,b) residue tables sum to their basin counts")

    sup = rows("out/support_comparison.csv")
    assert len(sup) == 4
    assert all(r["observed_word_types_equal_structural_set"] == "True" for r in sup)
    assert all(r["observed_not_structurally_valid"] == "0" for r in sup)
    assert all(r["structurally_valid_not_observed_in_range"] == "0" for r in sup)
    print("PASS observed 16-bit word sets equal exact structural sets for all 4 populations")

    chi = rows("out/chi_square_tests.csv")
    assert len(chi) == 30
    print("PASS chi_square_tests.csv has", len(chi), "rows")

    stepsup = rows("out/step_support_comparison.csv")
    assert len(stepsup) == 6
    step_sets = defaultdict(set)
    for r in rows("out/min_step_counts.csv"):
        step_sets[(r["map"], r["basin"])].add(int(r["first_step"]))
    for r in stepsup:
        a = tuple(r["group_a"].split("|"))
        b = tuple(r["group_b"].split("|"))
        only_a = sorted(step_sets[a] - step_sets[b])
        only_b = sorted(step_sets[b] - step_sets[a])
        assert int(r["only_a_count"]) == len(only_a)
        assert int(r["only_b_count"]) == len(only_b)
        assert r["only_a_steps"] == ";".join(str(x) for x in only_a)
        assert r["only_b_steps"] == ";".join(str(x) for x in only_b)
    print("PASS step_support_comparison.csv matches exact first-step support sets")


if __name__ == "__main__":
    main()
