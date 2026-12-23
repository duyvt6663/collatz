"""Check a proposed finite saving before using it at other scales (§16).

Use --example to replay two complete groups. With --group supply small
distinct terminal groups at one date, at least two --test BITS BUDGET
pairs and an explicit --relax factor. With --part use external bounds
and totals from one allocation, or ? for an unknown total. Include
unaffected parts. No finite report certifies uniformity.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
import json

if __package__:
    from .transfer import fits, number, profile, required_coverage
    from .visits import Row, Supply, bounds, comparison
else:
    from transfer import fits, number, profile, required_coverage
    from visits import Row, Supply, bounds, comparison


def visit_rows(groups, tests, factor):
    """A single terminal date ensures different labels never share earlier nodes."""
    if len(set(groups)) != len(groups) or len({h for h, _, _ in groups}) != 1:
        raise ValueError("use distinct terminal groups at a single date")
    if len(tests) < 2 or len({k for k, _ in tests}) != len(tests):
        raise ValueError("supply at least two tests with distinct bit lengths")
    if factor < 1 or any(k < 0 or limit <= 0 for k, limit in tests):
        raise ValueError("require factor >= 1, nonnegative bit lengths and positive budgets")
    upper_tests = [(k, b*factor) for k, b in tests]
    rows = []
    for h, v, j in groups:
        if h <= 0 or v <= 0 or not 0 <= j <= h:
            raise ValueError("invalid time, value or odd count")
        try:
            row = Row(h, v, j, coefficients=())
        except AssertionError as exc:
            raise ValueError("check the group, which needs positive inverse starts") from exc
        if not row.paths:
            raise ValueError("no positive inverse starts")
        s = Supply(row, integral=False)
        data = comparison(s, tests, compare=True, relax=factor if factor > 1 else None)
        trial = data["joint"]
        ceiling = data.get("sensitivity", {}).get("relaxed", trial)
        single_upper = data["single_upper"] if factor == 1 else min(
            bounds(s, [test])["upper"] for test in upper_tests)
        # Both witnesses pass at the largest budgets. Keep one, never their sum.
        witness = max((trial, ceiling), key=lambda b: b["lower"])["witness"]
        s.check_allocation(witness, upper_tests)
        limit = min(single_upper, ceiling["upper"])
        rows.append(dict(label=f"{h}/{v}/{j}", old_low=data["single_lower"],
                         old_high=single_upper, trial=min(trial["upper"], limit,
                                                          data["single_upper"]),
                         limit=limit, passing=sum(witness.values()), witness=witness,
                         first_factor=data.get("sensitivity", {}).get("first_factor")))
    return rows


def external_rows(parts):
    """Each supplied old bound is a fixed reference throughout the comparison."""
    rows = []
    for label, old, trial, limit, passing in parts:
        base = number(old)
        rows.append(dict(label=label, old_low=base, old_high=base, trial=number(trial),
                         limit=number(limit), passing=None if passing == "?" else number(passing)))
    return rows


def summarize(rows, *, baseline=None, discard=None, target=F(".00030472")):
    if (baseline is None) != (discard is None):
        raise ValueError("supply --baseline and --discard together")
    if any(n is not None and n < 0 for n in (baseline, discard, target)):
        raise ValueError("bounds must be nonnegative")
    totals = defaultdict(lambda: [F(0)]*5)
    complete = True
    for row in rows:
        name = row["label"]
        low, high, trial, limit, w = (row[k] for k in
                                      ("old_low", "old_high", "trial", "limit", "passing"))
        if not name.strip() or not (0 <= low <= high and 0 <= trial <= limit <= high):
            raise ValueError("require a label and 0 <= TRIAL <= LIMIT <= OLD")
        if w is not None and not 0 <= w <= limit:
            raise ValueError("passing allocation conflicts with the upper bound")
        complete &= w is not None
        for i, value in enumerate((low, high, trial, limit, w)):
            if value is not None:
                totals[name][i] += value

    # At every allowed budget the old optimum lies between low and high.
    # Form the numerator with low and the denominator with high throughout.
    lower = sum(v[0]**2 for v in totals.values())
    upper = sum(v[1]**2 for v in totals.values())
    if not upper:
        raise ValueError("the original squared weight is zero")
    def reduction(index):
        if not lower:
            return F(0), F(0), F(0)
        data = profile([(label, v[0], min(v[0], v[index])) for label, v in totals.items()])
        return (data["saving"]*lower/upper, data["loss"],
                data["coverage"]*lower/upper if data["loss"] else F(0))

    trial_gain = reduction(2)[0]
    gain, loss, coverage = reduction(3)
    # A common allocation at the largest budgets limits every claim that
    # must also hold there, including a proposed gain over the whole range.
    cap = 1-sum(v[4]**2 for v in totals.values())/upper if complete else None
    if cap is not None and gain > cap:
        raise ValueError("the proposed saving exceeds the allocation ceiling")
    report = dict(status="needs_transfer", labels=len(totals), rows=rows,
                  old_square_bounds=[lower, upper], trial_saving_lower=trial_gain,
                  range_saving_lower=gain, label_loss=loss, coverage_lower=coverage,
                  allocation_ceiling=cap,
                  allocation=("missing" if not complete else
                              "checked" if all("witness" in row for row in rows) else "supplied"),
                  assessment="missing_scale_bounds")
    if baseline is None:
        return report
    required = required_coverage(baseline, discard, target, loss)
    def enough(value):
        return fits(baseline, discard, target, value)

    report.update(baseline=baseline, discard=discard, target=target,
                  required_coverage=required, trial_fits=enough(trial_gain),
                  range_fits=enough(gain), threshold_fits=enough(coverage*loss*(2-loss)))
    if not complete:
        report["assessment"] = "missing_allocation"
    elif enough(0):
        report["assessment"] = "baseline_already_sufficient"
    elif cap is not None and not enough(cap):
        report["assessment"] = "allocation_blocks_target"
    elif enough(gain):
        report["assessment"] = "sufficient_if_uniform"
    else:
        report["assessment"] = "unresolved"
    return report


def display(r):
    def pct(v):
        return f"{float(v):.5%}"
    titles = {"illustration": "Illustrative example", "finite_groups": "Finite inverse groups",
              "supplied_bounds": "Supplied bounds"}
    decisions = {
        "missing_scale_bounds": "Supply both --baseline and --discard to compare with a target.",
        "missing_allocation": "The common allocation still needs to be checked.",
        "baseline_already_sufficient": "The baseline already meets the stated target.",
        "allocation_blocks_target": "The passing allocation rules out the saving needed with these inputs.",
        "sufficient_if_uniform": "The arithmetic suffices if the estimates hold uniformly.",
        "unresolved": "The bounds leave the target comparison open.",
    }
    print(titles[r["scope"]], "with", r["labels"],
          "terminal label." if r["labels"] == 1 else "terminal labels.")
    if "factor" in r:
        print("Each budget may increase by up to", pct(r["factor"]-1))
    print("1. The guaranteed drop in squared weight is", pct(r["trial_saving_lower"]),
          "at trial budgets and", pct(r["range_saving_lower"]), "across the range.")
    for row in r["rows"]:
        if row.get("first_factor") is not None:
            print("   First jump for", row["label"], "when all budgets rise by",
                  pct(row["first_factor"]-1))
    if r["label_loss"]:
        print("2. Labels losing at least", pct(r["label_loss"]), "of their mass account for",
              "at least", pct(r["coverage_lower"]), "of the original squared weight.")
        if "required_coverage" in r:
            need = r["required_coverage"]
            if need is None:
                print("   Even full coverage at this loss is insufficient for the stated bounds.")
            else:
                print("   Required coverage is approximately", pct(need[1]))
    else:
        print("2. No positive label loss was certified throughout the range.")
    if r["allocation"] == "missing":
        print("3. A common passing allocation is missing.")
    else:
        print("3. One passing allocation ("+r["allocation"]+") limits the saving to",
              pct(r["allocation_ceiling"]))
    if "range_fits" in r:
        print(f"Baseline {r['baseline']}, discarded norm {r['discard']}, target {r['target']}.")
        print("The trial bounds", "suffice." if r["trial_fits"] else "fall short.",
              "The bounds over the whole range", "suffice." if r["range_fits"] else "fall short.")
    print(decisions[r["assessment"]])
    print("The population, budget range and scale bounds still need justification at large deadlines.")


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("--example", action="store_true", help="illustrative budgets and scale bounds")
    source.add_argument("--group", nargs=3, type=int, action="append",
                        metavar=("TIME", "VALUE", "ODDS"))
    source.add_argument("--part", nargs=5, action="append",
                        metavar=("LABEL", "OLD", "TRIAL", "LIMIT", "PASSING"),
                        help="one disjoint part with a fixed old bound, trial upper, range upper "
                             "and weight attained at the largest budgets (or '?')")
    p.add_argument("--test", nargs=2, action="append", metavar=("BITS", "BUDGET"))
    p.add_argument("--relax", help="largest independent factor for each budget, at least 1")
    p.add_argument("--baseline", help="upper on delta^2 S/C")
    p.add_argument("--discard", help="upper on discarded norm / sqrt(C)")
    p.add_argument("--target", default=".00030472", help="squared target for R*_rho/C")
    p.add_argument("--json", action="store_true")
    a = p.parse_args()
    try:
        if (a.baseline is None) != (a.discard is None):
            p.error("supply --baseline and --discard together")
        if a.example and a.test:
            p.error("use --group for custom tests")
        if a.example and a.baseline is None and a.discard is None:
            a.baseline, a.discard = ".0005", "0"
        if a.part:
            if a.test or a.relax is not None:
                p.error("--part already supplies both budget comparisons")
            rows = external_rows(a.part)
            context = dict(scope="supplied_bounds")
        else:
            if not a.example and (not a.test or a.relax is None):
                p.error("give --test pairs and --relax explicitly for custom groups")
            groups = [(41, 11, 18), (41, 23, 18)] if a.example else list(map(tuple, a.group))
            tests = [(int(k), number(b)) for k, b in (a.test or [(1, "22"), (2, "24")])]
            factor = number("1.01" if a.relax is None else a.relax)
            rows = visit_rows(groups, tests, factor)
            context = dict(scope="illustration" if a.example else "finite_groups",
                           tests=tests, factor=factor)
        result = summarize(rows, baseline=number(a.baseline) if a.baseline is not None else None,
                           discard=number(a.discard) if a.discard is not None else None,
                           target=number(a.target))
    except (ValueError, ZeroDivisionError, RecursionError) as exc:
        p.error(str(exc))
    result.update(context)
    if a.json:
        print(json.dumps(result, default=str, indent=2))
    else:
        display(result)


if __name__ == "__main__":
    main()
