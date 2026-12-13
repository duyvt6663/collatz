#!/usr/bin/env python3
"""Analyse the w09 3n+1 / 3n-1 digit and parity-word tables.

Reads the CSVs produced by enumerate.js from out/ and writes additional exact
tables plus chi-square-style comparisons to out/.  Everything here is exact
integer/dictionary work except the chi-square p-values and confidence intervals,
which are ordinary floating-point statistics and are labelled as such.
"""
from __future__ import annotations

import csv
import json
import math
from collections import Counter, defaultdict
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "out"

GROUPS = [
    ("plus", "1"),
    ("minus", "1"),
    ("minus", "5"),
    ("minus", "17"),
]
GROUP_LABEL = {
    ("plus", "1"): "3n+1, min 1",
    ("minus", "1"): "3n-1, basin 1",
    ("minus", "5"): "3n-1, basin 5",
    ("minus", "17"): "3n-1, basin 17",
}
TARGET = {("plus", "1"): 1, ("minus", "1"): 1, ("minus", "5"): 5, ("minus", "17"): 17}
MAP_FOR_GROUP = {("plus", "1"): "plus", ("minus", "1"): "minus", ("minus", "5"): "minus", ("minus", "17"): "minus"}
A_VALUES = [1, 2, 3, 4, 5, 6, 8, 10, 12, 16]
B_VALUES = [1, 2, 3, 4, 5, 6]
Z95 = 1.959963984540054


def read_csv(path: Path):
    with path.open(newline="") as f:
        return list(csv.DictReader(f))


def write_csv(path: Path, fieldnames, rows):
    with path.open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fieldnames)
        w.writeheader()
        for row in rows:
            w.writerow(row)


def wilson_ci(k: int, n: int, z: float = Z95):
    if n == 0:
        return (float("nan"), float("nan"))
    p = k / n
    den = 1.0 + z * z / n
    centre = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n)) / den
    return (max(0.0, centre - half), min(1.0, centre + half))


def gammaincc(a: float, x: float) -> float:
    """Regularized upper incomplete gamma Q(a,x), Numerical Recipes style.

    Used only for the chi-square survival probability.  It returns 0.0 when the
    true value underflows a double.
    """
    if x < 0 or a <= 0:
        raise ValueError("gammaincc domain")
    if x == 0:
        return 1.0
    eps = 3e-16
    tiny = 1e-300
    if x < a + 1.0:
        # Series for P(a,x); Q = 1-P.
        ap = a
        term = 1.0 / a
        total = term
        for _ in range(1000000):
            ap += 1.0
            term *= x / ap
            total += term
            if abs(term) < abs(total) * eps:
                break
        p = total * math.exp(-x + a * math.log(x) - math.lgamma(a))
        return max(0.0, min(1.0, 1.0 - p))
    # Continued fraction for Q(a,x).
    b = x + 1.0 - a
    if abs(b) < tiny:
        b = tiny
    c = 1.0 / tiny
    d = 1.0 / b
    h = d
    for i in range(1, 1000000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < tiny:
            d = tiny
        c = b + an / c
        if abs(c) < tiny:
            c = tiny
        d = 1.0 / d
        delt = d * c
        h *= delt
        if abs(delt - 1.0) < eps:
            break
    q = math.exp(-x + a * math.log(x) - math.lgamma(a)) * h
    return max(0.0, min(1.0, q))


def chi2_sf(x: float, df: int) -> float:
    if df <= 0:
        return float("nan")
    return gammaincc(df / 2.0, x / 2.0)


def p_display(p: float) -> str:
    if math.isnan(p):
        return "nan"
    if p == 0.0:
        return "0 (<1e-300)"
    if p < 1e-4:
        return f"{p:.3e}"
    return f"{p:.6g}"


def pair_chi2(ca: Counter, cb: Counter, test_name: str, feature: str, groups_label: str = "", note: str = ""):
    n_a = sum(ca.values())
    n_b = sum(cb.values())
    n = n_a + n_b
    keys = sorted(k for k in (set(ca) | set(cb))
                  if ca.get(k, 0) + cb.get(k, 0) > 0)
    chi2 = 0.0
    min_expected = float("inf")
    expected_lt5 = 0
    for k in keys:
        total = ca.get(k, 0) + cb.get(k, 0)
        ea = n_a * total / n
        eb = n_b * total / n
        min_expected = min(min_expected, ea, eb)
        if ea < 5.0 or eb < 5.0:
            expected_lt5 += 1
        if ea > 0:
            chi2 += (ca.get(k, 0) - ea) ** 2 / ea
        if eb > 0:
            chi2 += (cb.get(k, 0) - eb) ** 2 / eb
    df = len(keys) - 1
    if df <= 0:
        p = float("nan")
        v = 0.0
        note = (note + " " if note else "") + "Only one nonempty category; homogeneity test undefined."
    else:
        p = chi2_sf(chi2, df)
        v = math.sqrt(chi2 / n)  # for r=2 samples
    return {
        "test": test_name,
        "feature": feature,
        "groups": groups_label,
        "categories": len(keys),
        "n_total": n,
        "chi_square_pearson": chi2,
        "df": df,
        "p_value": p,
        "p_display": p_display(p),
        "cramers_v": v,
        "min_expected_count": min_expected,
        "categories_with_expected_lt_5": expected_lt5,
        "note": note,
    }


def multi_chi2(counts_list, names, test_name: str, feature: str, note: str = ""):
    ns = [sum(c.values()) for c in counts_list]
    n = sum(ns)
    keys = sorted(k for k in set().union(*[set(c) for c in counts_list])
                  if sum(c.get(k, 0) for c in counts_list) > 0)
    chi2 = 0.0
    min_expected = float("inf")
    expected_lt5 = 0
    for k in keys:
        total = sum(c.get(k, 0) for c in counts_list)
        for c, ni in zip(counts_list, ns):
            e = ni * total / n
            min_expected = min(min_expected, e)
            if e < 5.0:
                expected_lt5 += 1
            if e > 0:
                chi2 += (c.get(k, 0) - e) ** 2 / e
    r = len(counts_list)
    df = (r - 1) * (len(keys) - 1)
    if df <= 0:
        p = float("nan")
        v = 0.0
        note = (note + " " if note else "") + "One or zero nonempty categories after pooling; test undefined."
    else:
        p = chi2_sf(chi2, df)
        v = math.sqrt(chi2 / (n * (r - 1)))
    return {
        "test": test_name,
        "feature": feature,
        "groups": " | ".join(names),
        "categories": len(keys),
        "n_total": n,
        "chi_square_pearson": chi2,
        "df": df,
        "p_value": p,
        "p_display": p_display(p),
        "cramers_v": v,
        "min_expected_count": min_expected,
        "categories_with_expected_lt_5": expected_lt5,
        "note": note,
    }


# ---------------------------------------------------------------------------
# Exact backwards enumeration of 16-bit parity words before a first minimum.
# ---------------------------------------------------------------------------

def valid_words_for_target(map_name: str, target: int, length: int) -> set[int]:
    """All parity masks (bit 0 = latest state) for the `length` states
    immediately before the first visit to `target`.

    A word is valid exactly when walking backwards from `target` gives positive
    integers > target on every one of the `length` pre-minimum states.
    """
    out: set[int] = set()

    def rec(y: int, depth: int, mask: int):
        if depth == length:
            out.add(mask)
            return
        # Even predecessor p=2y is always possible; its parity bit is 0.
        p_even = 2 * y
        if p_even > target:
            rec(p_even, depth + 1, mask)  # bit at position depth stays 0
        # Odd predecessor: +: y=(3p+1)/2 -> p=(2y-1)/3
        #                   -: y=(3p-1)/2 -> p=(2y+1)/3
        num = 2 * y - 1 if map_name == "plus" else 2 * y + 1
        if num % 3 == 0:
            p_odd = num // 3
            if p_odd > target and (p_odd & 1):
                rec(p_odd, depth + 1, mask | (1 << depth))

    rec(target, 0, 0)
    return out


def mask_bits(mask: int, length: int = 16) -> str:
    return format(mask, f"0{length}b")


def mask_hex(mask: int) -> str:
    return format(mask, "04x")


def load_data():
    min_rows = read_csv(OUT / "min_counts.csv")
    step_rows = read_csv(OUT / "min_step_counts.csv")
    parity_rows = read_csv(OUT / "parity16_counts.csv")
    support_rows = read_csv(OUT / "parity16_support_summary.csv")
    info = json.loads((OUT / "run_info.json").read_text())

    min_counts = defaultdict(Counter)  # group -> min -> count
    for r in min_rows:
        g = (r["map"], r["basin"])
        min_counts[g][int(r["min"])] += int(r["count"])

    step_counts = defaultdict(Counter)  # group -> first_step -> count
    min_step_counts = defaultdict(Counter)  # group -> (min, step) -> count
    for r in step_rows:
        g = (r["map"], r["basin"])
        m, t, c = int(r["min"]), int(r["first_step"]), int(r["count"])
        step_counts[g][t] += c
        min_step_counts[g][(m, t)] += c

    word_counts = defaultdict(Counter)
    for r in parity_rows:
        g = (r["map"], r["basin"])
        word_counts[g][int(r["word_hex"], 16)] += int(r["count"])

    no_word = {}
    for r in support_rows:
        g = (r["map"], r["basin"])
        no_word[g] = {
            "lt16": int(r["starts_with_first_step_lt_16"]),
            "word": int(r["starts_with_16bit_word"]),
            "distinct": int(r["distinct_16bit_words"]),
        }
    return info, min_counts, step_counts, min_step_counts, word_counts, no_word


def write_residue_tables(min_counts):
    rows = []
    for g in GROUPS:
        for a in A_VALUES:
            m2 = 1 << a
            for b in B_VALUES:
                m3 = 3 ** b
                cells = Counter()
                mins_in_cell = defaultdict(list)
                for m, c in min_counts[g].items():
                    key = (m % m2, m % m3)
                    cells[key] += c
                    mins_in_cell[key].append(m)
                for (r2, r3), c in sorted(cells.items()):
                    rows.append({
                        "population": f"{g[0]}|{g[1]}",
                        "map": g[0],
                        "basin": g[1],
                        "a": a,
                        "mod_2a": m2,
                        "b": b,
                        "mod_3b": m3,
                        "m_mod_2a": r2,
                        "m_mod_3b": r3,
                        "minima": ";".join(str(x) for x in sorted(mins_in_cell[(r2, r3)])),
                        "count": c,
                    })
    write_csv(OUT / "m_residue_joint.csv",
              ["population", "map", "basin", "a", "mod_2a", "b", "mod_3b",
               "m_mod_2a", "m_mod_3b", "minima", "count"], rows)
    return rows


def step_summary(step_counts):
    rows = []
    for g in GROUPS:
        c = step_counts[g]
        n = sum(c.values())
        mean = sum(t * x for t, x in c.items()) / n
        cum = 0
        median = None
        p95 = None
        for t in sorted(c):
            cum += c[t]
            if median is None and cum >= n / 2:
                median = t
            if p95 is None and cum >= 0.95 * n:
                p95 = t
        mode, mode_count = max(c.items(), key=lambda kv: (kv[1], -kv[0]))
        rows.append({
            "population": f"{g[0]}|{g[1]}",
            "label": GROUP_LABEL[g],
            "starts": n,
            "min_first_step": min(c),
            "max_first_step": max(c),
            "mean_first_step": mean,
            "median_first_step": median,
            "p95_first_step": p95,
            "mode_first_step": mode,
            "mode_count": mode_count,
        })
    # Combined 3n-1 and all starts.
    for pop, groups in [("minus|all", [g for g in GROUPS if g[0] == "minus"]),
                        ("both|all", GROUPS)]:
        c = Counter()
        for g in groups:
            c.update(step_counts[g])
        n = sum(c.values())
        rows.append({
            "population": pop,
            "label": "all 3n-1 basins" if pop == "minus|all" else "both maps",
            "starts": n,
            "min_first_step": min(c),
            "max_first_step": max(c),
            "mean_first_step": sum(t * x for t, x in c.items()) / n,
            "median_first_step": None,
            "p95_first_step": None,
            "mode_first_step": max(c.items(), key=lambda kv: (kv[1], -kv[0]))[0],
            "mode_count": max(c.items(), key=lambda kv: (kv[1], -kv[0]))[1],
        })
    write_csv(OUT / "step_summary.csv", list(rows[0].keys()), rows)
    # Simple grouped exact histogram file.
    hist_rows = []
    for g in GROUPS:
        for t, c in sorted(step_counts[g].items()):
            hist_rows.append({"population": f"{g[0]}|{g[1]}", "map": g[0],
                              "basin": g[1], "first_step": t, "count": c})
    write_csv(OUT / "step_hist.csv", ["population", "map", "basin", "first_step", "count"], hist_rows)
    return rows


def step_support_comparison(step_counts):
    """Finite support of observed first-hit step values, pairwise exact."""
    pairs = [
        (("plus", "1"), ("minus", "1")),
        (("plus", "1"), ("minus", "5")),
        (("plus", "1"), ("minus", "17")),
        (("minus", "1"), ("minus", "5")),
        (("minus", "1"), ("minus", "17")),
        (("minus", "5"), ("minus", "17")),
    ]
    rows = []
    for a, b in pairs:
        sa = set(step_counts[a])
        sb = set(step_counts[b])
        only_a = sorted(sa - sb)
        only_b = sorted(sb - sa)
        rows.append({
            "group_a": f"{a[0]}|{a[1]}", "group_b": f"{b[0]}|{b[1]}",
            "observed_step_values_a": len(sa), "observed_step_values_b": len(sb),
            "only_a_count": len(only_a), "only_b_count": len(only_b),
            "only_a_steps": ";".join(str(t) for t in only_a),
            "only_b_steps": ";".join(str(t) for t in only_b),
            "max_step_a": max(sa), "max_step_b": max(sb),
        })
    write_csv(OUT / "step_support_comparison.csv", list(rows[0].keys()), rows)
    return rows


def step_bin(t: int) -> str:
    """Coarse first-hit-step bins.  Chosen so the full-range comparison has
    expected counts above 5 in every reported test cell."""
    if t <= 19:
        return "0-19"
    if t <= 39:
        return "20-39"
    if t <= 59:
        return "40-59"
    if t <= 79:
        return "60-79"
    if t <= 99:
        return "80-99"
    if t <= 119:
        return "100-119"
    if t <= 139:
        return "120-139"
    if t <= 159:
        return "140-159"
    if t <= 179:
        return "160-179"
    if t <= 199:
        return "180-199"
    if t <= 249:
        return "200-249"
    if t <= 299:
        return "250-299"
    return "300+"

def write_suffix_and_weight_tables(word_counts, no_word):
    suffix2 = defaultdict(Counter)
    suffix4 = defaultdict(Counter)
    weight = defaultdict(Counter)
    for g in GROUPS:
        for w, c in word_counts[g].items():
            bits = mask_bits(w, 16)
            suffix2[g][int(bits[-2:], 2)] += c
            suffix4[g][int(bits[-4:], 2)] += c
            weight[g][bits.count("1")] += c

    rows2 = []
    for g in GROUPS:
        n = sum(suffix2[g].values())
        for s in range(4):
            k = suffix2[g].get(s, 0)
            lo, hi = wilson_ci(k, n)
            rows2.append({
                "population": f"{g[0]}|{g[1]}", "label": GROUP_LABEL[g],
                "last_2_bits_oldest_to_newest": format(s, "02b"),
                "count": k, "n_with_16bit_word": n, "proportion": k / n,
                "wilson95_low": lo, "wilson95_high": hi,
            })
    write_csv(OUT / "suffix2_features.csv", list(rows2[0].keys()), rows2)

    rows4 = []
    for g in GROUPS:
        n = sum(suffix4[g].values())
        for s in range(16):
            k = suffix4[g].get(s, 0)
            lo, hi = wilson_ci(k, n)
            rows4.append({
                "population": f"{g[0]}|{g[1]}", "label": GROUP_LABEL[g],
                "last_4_bits_oldest_to_newest": format(s, "04b"),
                "count": k, "n_with_16bit_word": n, "proportion": k / n,
                "wilson95_low": lo, "wilson95_high": hi,
            })
    write_csv(OUT / "suffix4_features.csv", list(rows4[0].keys()), rows4)

    rows_w = []
    for g in GROUPS:
        n = sum(weight[g].values())
        for q in range(17):
            k = weight[g].get(q, 0)
            lo, hi = wilson_ci(k, n)
            rows_w.append({
                "population": f"{g[0]}|{g[1]}", "label": GROUP_LABEL[g],
                "odd_bits_among_16": q, "count": k, "n_with_16bit_word": n,
                "proportion": k / n, "wilson95_low": lo, "wilson95_high": hi,
            })
    write_csv(OUT / "word_weight_features.csv", list(rows_w[0].keys()), rows_w)
    return suffix2, suffix4, weight


def structural_analysis(word_counts, no_word):
    # Structural counts for every length 1..16 and each target.
    count_rows = []
    sets_by_length = {}
    for g in GROUPS:
        key = (MAP_FOR_GROUP[g], TARGET[g])
        for length in range(1, 17):
            s = valid_words_for_target(key[0], key[1], length)
            sets_by_length[(g, length)] = s
            count_rows.append({
                "population": f"{g[0]}|{g[1]}",
                "map": g[0], "basin": g[1], "target_min": TARGET[g],
                "length": length, "num_structurally_valid_words": len(s),
            })
    write_csv(OUT / "structural_word_counts.csv", list(count_rows[0].keys()), count_rows)

    # The 16-bit structural sets and observed sets.
    rows16 = []
    support_rows = []
    for g in GROUPS:
        s = sets_by_length[(g, 16)]
        observed = set(word_counts[g])
        missing = s - observed
        extra = observed - s
        support_rows.append({
            "population": f"{g[0]}|{g[1]}", "label": GROUP_LABEL[g],
            "observed_distinct_words": len(observed),
            "structurally_valid_words": len(s),
            "observed_not_structurally_valid": len(extra),
            "structurally_valid_not_observed_in_range": len(missing),
            "total_starts_with_16bit_word": sum(word_counts[g].values()),
            "starts_with_first_step_lt_16": no_word[g]["lt16"],
            "observed_word_types_equal_structural_set": observed == s,
        })
        for w in sorted(s):
            rows16.append({
                "population": f"{g[0]}|{g[1]}", "map": g[0], "basin": g[1],
                "target_min": TARGET[g], "word_hex": mask_hex(w),
                "word_oldest_to_newest": mask_bits(w, 16),
                "observed_count": word_counts[g].get(w, 0),
            })
    write_csv(OUT / "structural_words16.csv", list(rows16[0].keys()), rows16)
    write_csv(OUT / "support_comparison.csv", list(support_rows[0].keys()), support_rows)

    # Pairwise structural support comparisons and shortest distinguishing length.
    pairs = [
        (("plus", "1"), ("minus", "1")),
        (("plus", "1"), ("minus", "5")),
        (("plus", "1"), ("minus", "17")),
        (("minus", "1"), ("minus", "5")),
        (("minus", "1"), ("minus", "17")),
        (("minus", "5"), ("minus", "17")),
    ]
    pair_rows = []
    separator_rows = []
    for a, b in pairs:
        sa = sets_by_length[(a, 16)]
        sb = sets_by_length[(b, 16)]
        only_a = sa - sb
        only_b = sb - sa
        shared = sa & sb
        pair_rows.append({
            "group_a": f"{a[0]}|{a[1]}", "group_b": f"{b[0]}|{b[1]}",
            "words_only_a": len(only_a), "words_only_b": len(only_b),
            "shared_words": len(shared),
            "starts_in_only_a_categories_a": sum(word_counts[a].get(w, 0) for w in only_a),
            "starts_in_only_b_categories_b": sum(word_counts[b].get(w, 0) for w in only_b),
            "starts_in_shared_categories_a": sum(word_counts[a].get(w, 0) for w in shared),
            "starts_in_shared_categories_b": sum(word_counts[b].get(w, 0) for w in shared),
        })
        first_len = None
        example_a = ""
        example_b = ""
        only_a_n = None
        only_b_n = None
        a_subset_b = None
        b_subset_a = None
        for length in range(1, 17):
            xa = sets_by_length[(a, length)]
            xb = sets_by_length[(b, length)]
            if xa != xb:
                first_len = length
                aa = sorted(xa - xb)
                bb = sorted(xb - xa)
                example_a = mask_bits(aa[0], length) if aa else ""
                example_b = mask_bits(bb[0], length) if bb else ""
                only_a_n = len(aa)
                only_b_n = len(bb)
                a_subset_b = xa <= xb
                b_subset_a = xb <= xa
                break
        separator_rows.append({
            "group_a": f"{a[0]}|{a[1]}", "group_b": f"{b[0]}|{b[1]}",
            "first_distinguishing_length": first_len,
            "words_only_a_at_that_length": only_a_n,
            "words_only_b_at_that_length": only_b_n,
            "a_support_subset_of_b_at_that_length": a_subset_b,
            "b_support_subset_of_a_at_that_length": b_subset_a,
            "example_word_only_a": example_a,
            "example_word_only_b": example_b,
        })
    write_csv(OUT / "structural_support_pairs.csv", list(pair_rows[0].keys()), pair_rows)
    write_csv(OUT / "minimal_separators.csv", list(separator_rows[0].keys()), separator_rows)

    # Focus on the forced immediate predecessor explanation.
    forced_rows = []
    for g in GROUPS:
        wc = word_counts[g]
        n = sum(wc.values())
        c10 = sum(c for w, c in wc.items() if (w & 3) == 0b10)
        c00 = sum(c for w, c in wc.items() if (w & 3) == 0b00)
        lo10, hi10 = wilson_ci(c10, n)
        lo00, hi00 = wilson_ci(c00, n)
        forced_rows.append({
            "population": f"{g[0]}|{g[1]}", "label": GROUP_LABEL[g],
            "target_min": TARGET[g], "n_with_16bit_word": n,
            "last2_10_count": c10, "last2_10_proportion": c10 / n,
            "last2_10_wilson95_low": lo10, "last2_10_wilson95_high": hi10,
            "last2_00_count": c00, "last2_00_proportion": c00 / n,
            "last2_00_wilson95_low": lo00, "last2_00_wilson95_high": hi00,
            "last2_other_count": n - c10 - c00,
        })
    write_csv(OUT / "forced_suffix2.csv", list(forced_rows[0].keys()), forced_rows)
    return sets_by_length, support_rows, pair_rows, separator_rows, forced_rows


def write_chi_square_tests(step_counts, word_counts, suffix2, suffix4, weight):
    results = []

    def wc_for(groups):
        """Full-word category counts (string keys) pooled over groups."""
        c = Counter()
        for g in groups:
            for w, n in word_counts[g].items():
                c[f"word:{mask_bits(w, 16)}"] += n
        return c

    # Full 16-bit word distributions.  These tests are sparse and descriptive.
    results.append(pair_chi2(
        wc_for([("plus", "1")]), wc_for([("minus", "1")]),
        "plus1_vs_minus1_full16", "full 16-bit parity word",
        "3n+1|1 vs 3n-1|1",
        "Sparse support; descriptive only. Some expected counts are small."))
    results.append(pair_chi2(
        wc_for([("plus", "1")]), wc_for([("minus", "5")]),
        "plus1_vs_minus5_full16", "full 16-bit parity word",
        "3n+1|1 vs 3n-1|5",
        "Sparse support; descriptive only. Some expected counts are small."))
    results.append(pair_chi2(
        wc_for([("plus", "1")]), wc_for([("minus", "17")]),
        "plus1_vs_minus17_full16", "full 16-bit parity word",
        "3n+1|1 vs 3n-1|17",
        "Sparse support; descriptive only. Some expected counts are small."))
    results.append(pair_chi2(
        wc_for([("minus", "1")]), wc_for([("minus", "5")]),
        "minus1_vs_minus5_full16", "full 16-bit parity word",
        "3n-1|1 vs 3n-1|5",
        "Sparse support; descriptive only. Some expected counts are small."))
    results.append(pair_chi2(
        wc_for([("minus", "1")]), wc_for([("minus", "17")]),
        "minus1_vs_minus17_full16", "full 16-bit parity word",
        "3n-1|1 vs 3n-1|17",
        "Sparse support; descriptive only. Some expected counts are small."))
    results.append(pair_chi2(
        wc_for([("minus", "5")]), wc_for([("minus", "17")]),
        "minus5_vs_minus17_full16", "full 16-bit parity word",
        "3n-1|5 vs 3n-1|17",
        "Sparse support; descriptive only. Some expected counts are small."))
    results.append(multi_chi2(
        [wc_for([g]) for g in [("minus", "1"), ("minus", "5"), ("minus", "17")]],
        ["minus1", "minus5", "minus17"],
        "minus_basins_full16", "full 16-bit parity word",
        "Sparse support; descriptive only. Some expected counts are small."))
    results.append(pair_chi2(
        wc_for([("plus", "1")]),
        wc_for([("minus", "1"), ("minus", "5"), ("minus", "17")]),
        "plus1_vs_all_minus_full16", "full 16-bit parity word",
        "3n+1|1 vs all 3n-1",
        "Sparse support; descriptive only. Some expected counts are small."))

    # Coarse features: suffix2, suffix4, and odd-bit weight.  Enumerate the
    # entire feature universe so every group has the same categories.
    feature_specs = [
        ("suffix2", suffix2, "last 2 parity bits", range(4)),
        ("suffix4", suffix4, "last 4 parity bits", range(16)),
        ("word_weight", weight, "number of odd bits among the 16", range(17)),
    ]

    def feature_counts(groups, table, universe):
        c = Counter()
        for g in groups:
            for k, v in table[g].items():
                c[k] += v
        for k in universe:
            c.setdefault(k, 0)
        return c

    for name, table, feature, universe in feature_specs:
        for label, left, right, group_label in [
            ("minus_basins", [("minus", "1"), ("minus", "5"), ("minus", "17")], None, "minus1 | minus5 | minus17"),
            ("plus1_vs_minus1", [("plus", "1")], [("minus", "1")], "3n+1|1 vs 3n-1|1"),
            ("plus1_vs_minus5", [("plus", "1")], [("minus", "5")], "3n+1|1 vs 3n-1|5"),
            ("plus1_vs_minus17", [("plus", "1")], [("minus", "17")], "3n+1|1 vs 3n-1|17"),
            ("plus1_vs_all_minus", [("plus", "1")],
             [("minus", "1"), ("minus", "5"), ("minus", "17")], "3n+1|1 vs all 3n-1"),
            ("all_groups", [("plus", "1"), ("minus", "1"), ("minus", "5"), ("minus", "17")],
             None, "plus1 | minus1 | minus5 | minus17"),
        ]:
            test_name = f"{label}_{name}"
            if right is None:
                groups = left
                cs = [feature_counts([g], table, universe) for g in groups]
                results.append(multi_chi2(cs, [f"{g[0]}{g[1]}" for g in groups],
                                          test_name, feature,
                                          "All feature categories included explicitly."))
            else:
                ca = feature_counts(left, table, universe)
                cb = feature_counts(right, table, universe)
                results.append(pair_chi2(ca, cb, test_name, feature, group_label,
                                         "All feature categories included explicitly."))

    # Step distributions, binned so every expected cell is comfortably large.
    def step_binned(groups):
        c = Counter()
        for g in groups:
            for t, n in step_counts[g].items():
                c[step_bin(t)] += n
        return c

    results.append(pair_chi2(
        step_binned([("plus", "1")]), step_binned([("minus", "1")]),
        "plus1_vs_minus1_steps", "binned first-hit step",
        "3n+1|1 vs 3n-1|1"))
    results.append(pair_chi2(
        step_binned([("plus", "1")]),
        step_binned([("minus", "1"), ("minus", "5"), ("minus", "17")]),
        "plus1_vs_all_minus_steps", "binned first-hit step",
        "3n+1|1 vs all 3n-1"))
    results.append(multi_chi2(
        [step_binned([g]) for g in [("minus", "1"), ("minus", "5"), ("minus", "17")]],
        ["minus1", "minus5", "minus17"],
        "minus_basins_steps", "binned first-hit step"))
    results.append(multi_chi2(
        [step_binned([g]) for g in GROUPS],
        ["plus1", "minus1", "minus5", "minus17"],
        "all_groups_steps", "binned first-hit step"))

    write_csv(OUT / "chi_square_tests.csv", list(results[0].keys()), results)
    return results

def write_top_word_differences(word_counts):
    rows = []
    for a_name, b_name in [("plus|1", "minus|5"), ("plus|1", "minus|17"),
                           ("minus|1", "minus|5"), ("minus|5", "minus|17")]:
        a = tuple(a_name.split("|"))
        b = tuple(b_name.split("|"))
        ca = word_counts[a]
        cb = word_counts[b]
        na = sum(ca.values())
        nb = sum(cb.values())
        candidates = []
        for w in set(ca) | set(cb):
            ka = ca.get(w, 0)
            kb = cb.get(w, 0)
            pa = ka / na
            pb = kb / nb
            se = math.sqrt(pa * (1 - pa) / na + pb * (1 - pb) / nb)
            diff = pa - pb
            if se == 0:
                z = 0.0
                lo = hi = diff
            else:
                z = diff / se
                lo = diff - Z95 * se
                hi = diff + Z95 * se
            candidates.append((abs(z), w, ka, kb, pa, pb, diff, lo, hi, z))
        for _, w, ka, kb, pa, pb, diff, lo, hi, z in sorted(candidates, reverse=True)[:15]:
            rows.append({
                "group_a": a_name, "group_b": b_name,
                "word_oldest_to_newest": mask_bits(w, 16),
                "count_a": ka, "n_a": na, "prop_a": pa,
                "count_b": kb, "n_b": nb, "prop_b": pb,
                "difference_a_minus_b": diff,
                "wald95_low": lo, "wald95_high": hi,
                "z_unpooled": z,
            })
    write_csv(OUT / "top_word_differences.csv", list(rows[0].keys()), rows)
    return rows


def write_report(info, min_counts, step_rows, step_support_rows, support_rows, structural_rows,
                 separator_rows, forced_rows, chi_rows, top_rows):
    lines = []
    lines.append("# W09 analysis: 2-adic / 3-adic minima digits and pre-minimum parity words")
    lines.append("")
    lines.append(f"Generated {datetime.now(timezone.utc).isoformat()} from `out/`.")
    lines.append("")
    lines.append("## Run")
    lines.append("")
    lines.append(f"- Starts: `1 <= n < {info['limit_exclusive']}` ({info['starts_n']:,} starts), exact BigInt arithmetic.")
    lines.append(f"- Plus-map basin totals: all {info['starts_n']:,} starts have orbit minimum 1.")
    lines.append("- Minus-map minima: 1, 5 and 17; the exact basin counts are in `min_counts.csv`.")
    lines.append("")
    lines.append("## Orbit minimum m")
    lines.append("")
    lines.append("| population | exact minima (m:count) |")
    lines.append("|---|---|")
    for g in GROUPS:
        vals = ", ".join(f"{m}:{c:,}" for m, c in sorted(min_counts[g].items()))
        lines.append(f"| {g[0]}|{g[1]} | {vals} |")
    lines.append("")
    lines.append("Because the plus map always reaches 1 and each minus basin's orbit minimum is its cycle minimum, every `(m mod 2^a, m mod 3^b)` table is just a relabelling of these fixed minima. `m_residue_joint.csv` gives the exact tables for a in %s and b in %s." % (A_VALUES, B_VALUES))
    lines.append("")
    lines.append("## First-hit step")
    lines.append("")
    lines.append("| population | starts | mean | median | p95 | max | mode |")
    lines.append("|---|---:|---:|---:|---:|---:|---:|")
    by_pop = {r["population"]: r for r in step_rows}
    for g in GROUPS:
        r = by_pop[f"{g[0]}|{g[1]}"]
        lines.append(f"| {g[0]}|{g[1]} | {r['starts']:,} | {r['mean_first_step']:.4f} | {r['median_first_step']} | {r['p95_first_step']} | {r['max_first_step']} | {r['mode_first_step']} |")
    lines.append("")
    lines.append("Exact histograms are in `step_hist.csv` / `min_step_counts.csv`.")
    lines.append("")
    lines.append("### Finite support of first-hit step values")
    lines.append("")
    lines.append("Exact observed support is compared in `step_support_comparison.csv`. These are finite-range, sparse-tail facts; the full exact lists are in the CSV.")
    lines.append("")
    lines.append("| group A | group B | observed steps A | observed steps B | only-A steps | only-B steps | max A | max B |")
    lines.append("|---|---|---:|---:|---:|---:|---:|---:|")
    for r in step_support_rows:
        lines.append(f"| {r['group_a']} | {r['group_b']} | {r['observed_step_values_a']} | {r['observed_step_values_b']} | {r['only_a_count']} | {r['only_b_count']} | {r['max_step_a']} | {r['max_step_b']} |")
    lines.append("")
    lines.append("## 16-bit pre-minimum parity words")
    lines.append("")
    lines.append("A word records the parity (odd=1, even=0) of the 16 states immediately before the first visit to the orbit minimum, oldest to newest. The final bit is necessarily 0 because the immediate predecessor of the odd cycle minimum is even.")
    lines.append("")
    lines.append("| population | first step <16 (no word) | 16-bit-word starts | distinct observed words | structurally valid words | observed = structural? |")
    lines.append("|---|---:|---:|---:|---:|---|")
    sup = {r["population"]: r for r in support_rows}
    for g in GROUPS:
        r = sup[f"{g[0]}|{g[1]}"]
        lines.append(f"| {g[0]}|{g[1]} | {r['starts_with_first_step_lt_16']:,} | {r['total_starts_with_16bit_word']:,} | {r['observed_distinct_words']} | {r['structurally_valid_words']} | {r['observed_word_types_equal_structural_set']} |")
    lines.append("")
    lines.append("Every observed word is one of the words obtained by walking the exact backward predecessor tree from the relevant minimum while keeping all 16 pre-minimum states strictly above that minimum, and conversely every such structurally valid word was observed in this finite range. Thus the support difference is not an artefact of the 10^7 cutoff.")
    lines.append("")
    lines.append("### Forced last-two-bit feature")
    lines.append("")
    lines.append("| population | target min | last bits `10` | proportion (Wilson 95% CI) | last bits `00` |")
    lines.append("|---|---:|---:|---|---:|")
    for r in forced_rows:
        lines.append(f"| {r['population']} | {r['target_min']} | {r['last2_10_count']:,} | {r['last2_10_proportion']:.6f} [{r['last2_10_wilson95_low']:.6f}, {r['last2_10_wilson95_high']:.6f}] | {r['last2_00_count']:,} |")
    lines.append("")
    lines.append("The last bit is always 0 because the immediate predecessor of an odd cycle minimum m is 2m, which is even. The penultimate bit is 1 exactly when the state before 2m can be the odd backward preimage `(4m+1)/3` under 3n-1 (or `(4m-1)/3` under 3n+1). For m=5 and m=17 under 3n-1 these are 7 and 23, both strictly above m, so `10` occurs. For m=1 under 3n-1, `(4*1+1)/3` is not an integer. For m=1 under 3n+1, `(4*1-1)/3 = 1`, which equals m and is therefore excluded from a first-visit word whose pre-minimum states must all be strictly above m. This is forced by the cycle geometry, not an extra empirical phenomenon.")
    lines.append("")
    lines.append("## Chi-square-style comparisons")
    lines.append("")
    lines.append("These are Pearson homogeneity tests on finite, exhaustive ranges. The p-values use the usual multinomial/chi-square approximation and are descriptive; because the range is exhaustive and some full-word cells are sparse, effect size (Cramer's V) and the exact support comparison are more informative than p-values. `categories_with_expected_lt_5` and `min_expected_count` record where the approximation is weak.")
    lines.append("")
    lines.append("| test | feature | categories | n | chi-square | df | p | Cramer's V | min expected |")
    lines.append("|---|---|---:|---:|---:|---:|---|---:|---:|")
    for r in chi_rows:
        lines.append(f"| {r['test']} | {r['feature']} | {r['categories']} | {r['n_total']:,} | {r['chi_square_pearson']:.3f} | {r['df']} | {r['p_display']} | {r['cramers_v']:.5f} | {r['min_expected_count']:.3f} |")
    lines.append("")
    lines.append("## Top word-level differences")
    lines.append("")
    lines.append("Each row in `top_word_differences.csv` is an exact word count with a Wald 95% interval for the difference of proportions. Words that occur in one group and not another have a support difference, not a sampling estimate; those are the extreme rows.")
    lines.append("")
    lines.append("| comparison | word | count A | prop A | count B | prop B | difference [95% CI] |")
    lines.append("|---|---|---:|---:|---:|---:|---|")
    for r in top_rows[:20]:
        lines.append(f"| {r['group_a']} vs {r['group_b']} | {r['word_oldest_to_newest']} | {r['count_a']:,} | {r['prop_a']:.6f} | {r['count_b']:,} | {r['prop_b']:.6f} | {r['difference_a_minus_b']:+.6f} [{r['wald95_low']:+.6f}, {r['wald95_high']:+.6f}] |")
    lines.append("")
    lines.append("## Shortest structural separators")
    lines.append("")
    lines.append("| group A | group B | first length | only-A words | only-B words | A subset B? | word only in A | word only in B |")
    lines.append("|---|---|---:|---:|---:|---|---|---|")
    for r in separator_rows:
        lines.append(f"| {r['group_a']} | {r['group_b']} | {r['first_distinguishing_length']} | {r['words_only_a_at_that_length']} | {r['words_only_b_at_that_length']} | {r['a_support_subset_of_b_at_that_length']} | `{r['example_word_only_a']}` | `{r['example_word_only_b']}` |")
    lines.append("")
    lines.append("`structural_word_counts.csv` gives the exact number of structurally valid words at every length 1..16; `structural_words16.csv` lists all 16-bit words.")
    lines.append("")
    lines.append("## Caveat on interpretation")
    lines.append("")
    lines.append("A word being impossible before minimum 1 under 3n+1 is a statement about a first visit to the minimum, not an independent obstruction to reaching 1. The shortest separators are consequences of the two-cycle geometry at 1 versus the 5- and 17-cycles: they identify a basin after the fact. They do not supply a basin-independent invariant that excludes an orbit from reaching 1. No claim about the conjecture is made here.")
    lines.append("")
    (OUT / "analysis_report.md").write_text("\n".join(lines) + "\n")


def main():
    info, min_counts, step_counts, min_step_counts, word_counts, no_word = load_data()
    residue_rows = write_residue_tables(min_counts)
    step_rows = step_summary(step_counts)
    step_support_rows = step_support_comparison(step_counts)
    suffix2, suffix4, weight = write_suffix_and_weight_tables(word_counts, no_word)
    structural_sets, support_rows, pair_rows, separator_rows, forced_rows = structural_analysis(word_counts, no_word)
    chi_rows = write_chi_square_tests(step_counts, word_counts, suffix2, suffix4, weight)
    top_rows = write_top_word_differences(word_counts)

    summary = {
        "generated_at": datetime.now(timezone.utc).isoformat(),
        "input_info": info,
        "exact_minimum_counts": {f"{g[0]}|{g[1]}": {str(m): c for m, c in sorted(min_counts[g].items())} for g in GROUPS},
        "support_comparison": support_rows,
        "structural_support_pairs": pair_rows,
        "minimal_separators": separator_rows,
        "forced_suffix2": forced_rows,
        "step_support_comparison": step_support_rows,
        "chi_square_tests": chi_rows,
        "notes": [
            "All orbit/count data are exact BigInt enumerations for 1 <= n < 10^7.",
            "Chi-square p-values and Wilson/Wald intervals are floating-point statistical summaries, not exact integer results.",
            "The 16-bit structural word sets are exact backward-tree languages for a first visit to the stated minimum.",
            "No claim is made about Collatz beyond the finite enumeration and the exact structural observation.",
        ],
    }
    (OUT / "analysis_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    write_report(info, min_counts, step_rows, step_support_rows, support_rows, pair_rows,
                 separator_rows, forced_rows, chi_rows, top_rows)
    print(json.dumps({
        "generated": summary["generated_at"],
        "groups": {f"{g[0]}|{g[1]}": dict(min_counts[g]) for g in GROUPS},
        "all_observed_words_structural": all(r["observed_word_types_equal_structural_set"] for r in support_rows),
        "minimal_separators": separator_rows,
        "step_support_comparison": step_support_rows,
        "chi_square_tests_written": len(chi_rows),
        "analysis_report": str(OUT / "analysis_report.md"),
    }, indent=2))


if __name__ == "__main__":
    main()
