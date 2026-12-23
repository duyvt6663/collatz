"""Compare finite visit losses with a proposed uniform bound (§16).

Each --group LABEL OLD NEW represents a disjoint part of one terminal label.
Include unaffected parts. Alternatively supply --loss and optional --coverage
as hypotheses. Use --baseline B and --discard E together to test the budget
sqrt(B*(1-saving)) + E <= sqrt(target). Inputs are decimals or fractions.
This arithmetic cannot verify a population, a budget or a uniform estimate.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F
import json
from math import isqrt
import re


def number(text):
    if not re.fullmatch(r"(?:[0-9]{1,64}(?:/[0-9]{1,64})?|[0-9]{0,64}\.[0-9]{1,64})", text):
        raise ValueError("expected a nonnegative decimal or fraction")
    return F(text)


def phi(loss):
    return loss*(2-loss)


def powers(repair, loss):
    """Bound the old square on labels with a loss at least c M^(-loss)."""
    exponent = 2*(loss-repair)
    return dict(scope="conditional_as_M_grows", status="needs_transfer",
                repair_decay=repair, loss_decay=loss,
                covered_square_over_C_exponent=exponent,
                vanishing_share_of_C=exponent < 0,
                hypothesis="The same allocation passes with deficit norm / sqrt(C) "
                           "at most M^(-repair) up to logarithms. "
                           "The relative loss is at least a constant times M^(-loss).")


def threshold(by_loss, cutoff):
    """Largest lower bound from one threshold, or the specified threshold."""
    if cutoff is not None:
        return cutoff, sum((w for r, w in by_loss.items() if r >= cutoff), F(0))
    tail = F(0)
    best = None
    for r, weight in sorted(by_loss.items(), reverse=True):
        tail += weight
        candidate = (phi(r)*tail, r, tail)
        if best is None or candidate > best:
            best = candidate
    return best[1:]


def profile(groups, loss=None):
    """Sum parts within labels before squaring. Keep both coverage measures."""
    groups = list(groups)
    totals = defaultdict(lambda: [F(0), F(0)])
    for label, old, new in groups:
        if not label.strip() or not 0 <= new <= old:
            raise ValueError("each label needs 0 <= NEW <= OLD")
        totals[label][0] += old
        totals[label][1] += new
    mass = sum(old**2 for old, _ in totals.values())
    if not mass:
        raise ValueError("positive original squared weight required for a fraction")
    by_loss = defaultdict(lambda: F(0))
    for old, new in totals.values():
        if old:
            by_loss[F(old-new, old)] += F(old**2, mass)
    parts = defaultdict(lambda: F(0))
    for label, old, new in groups:
        if old:
            parts[F(old-new, old)] += F(old*totals[label][0], mass)
    part_loss, part_coverage = threshold(parts, loss)
    loss, coverage = threshold(by_loss, loss)
    return dict(labels=len(totals), original_square=mass, loss=loss, coverage=coverage,
                part_loss=part_loss, part_coverage=part_coverage,
                part_threshold_saving=part_coverage*phi(part_loss),
                saving=sum(w*phi(r) for r, w in by_loss.items()),
                deficit_square=sum(w*r*r for r, w in by_loss.items()))


def fits(b, e, t, saving):
    """Exact even at equality. Check the sign before squaring."""
    residual = b*(1-saving)
    margin = t-e*e-residual
    return margin >= 0 and margin**2 >= 4*e*e*residual


def required_coverage(b, e, t, loss):
    """Enclose the threshold. All feasibility decisions use fits directly."""
    if fits(b, e, t, 0):
        return [F(0), F(0)]
    if not fits(b, e, t, phi(loss)):
        return None
    divisor = b*phi(loss)
    constant = F(b-t-e*e, divisor)
    square = F(4*e*e*t, divisor**2)
    n, d = isqrt(square.numerator), isqrt(square.denominator)
    if n*n == square.numerator and d*d == square.denominator:
        return [constant+F(n, d)]*2
    scale = 10**15
    floor = isqrt(square.numerator*scale**2 // square.denominator)
    return [max(F(0), constant+F(floor, scale)), min(F(1), constant+F(floor+1, scale))]


def assess(*, groups=(), loss=None, coverage=None, baseline=None, discard=None,
           target=F("0.00030472"), repair=None):
    if any(v is not None and not 0 <= v <= 1 for v in (loss, coverage)):
        raise ValueError("loss and coverage are fractions between zero and one")
    if any(v is not None and v < 0 for v in (baseline, discard, target, repair)):
        raise ValueError("bounds must be nonnegative")
    if (baseline is None) != (discard is None):
        raise ValueError("supply --baseline and --discard together")
    if groups:
        if coverage is not None:
            raise ValueError("coverage is computed from the supplied groups")
        result = dict(scope="finite_labels", **profile(groups, loss))
        loss, coverage = result["loss"], result["coverage"]
    else:
        if loss is None:
            raise ValueError("supply --group or --loss")
        result = dict(scope="hypothetical", loss=loss, coverage=coverage)
    result.update(status="needs_transfer", full_coverage_saving=phi(loss))
    if coverage is not None:
        result["threshold_saving"] = coverage*phi(loss)
    if repair is not None:
        result.update(repair=repair, saving_ceiling=phi(min(F(1), repair)))
        if loss:
            result["coverage_ceiling"] = min(F(1), F(repair, loss)**2)
        if coverage is not None and result.get("deficit_square", coverage*loss**2) > repair**2:
            result["status"] = "inconsistent_bounds"
    if baseline is not None:
        required = required_coverage(baseline, discard, target, loss)
        result.update(baseline=baseline, discard=discard, target=target,
                      required_coverage=required)
        if coverage is not None:
            result["threshold_fits"] = fits(baseline, discard, target, result["threshold_saving"])
        if groups:
            result["profile_fits"] = fits(baseline, discard, target, result["saving"])
            result["part_threshold_fits"] = fits(baseline, discard, target,
                                                 result["part_threshold_saving"])
        if repair is not None:
            result["repair_ceiling_fits"] = fits(
                baseline, discard, target, phi(loss)*result.get("coverage_ceiling", 1))
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--group", nargs=3, action="append", metavar=("LABEL", "OLD", "NEW"))
    p.add_argument("--loss", help="relative loss within a terminal label")
    p.add_argument("--coverage", help="fraction of the original squared weight at that loss")
    p.add_argument("--baseline", help="upper bound on delta^2 sum(U_i^2)/C")
    p.add_argument("--discard", help="upper bound on discarded label norm / sqrt(C)")
    p.add_argument("--target", help="target for R*_rho/C (default .00030472)")
    p.add_argument("--repair", help="relative norm of deficits for one passing allocation")
    p.add_argument("--powers", nargs=2, metavar=("REPAIR", "LOSS"),
                   help="decay powers in M for deficit norm / sqrt(C) and relative label loss")
    p.add_argument("--json", action="store_true")
    args = p.parse_args()
    try:
        values = {k: number(v) for k, v in vars(args).items()
                  if k not in ("json", "group", "powers") and v is not None}
        if args.powers:
            if args.group or values:
                p.error("--powers is separate from finite and threshold comparisons")
            r = powers(*map(number, args.powers))
        else:
            rows = [(label, number(old), number(new)) for label, old, new in (args.group or [])]
            r = assess(groups=rows, **values)
    except (ValueError, ZeroDivisionError) as exc:
        p.error(str(exc))
    if args.json:
        print(json.dumps(r, indent=2, default=str))
        return
    print(r["scope"], r["status"])
    for key, value in r.items():
        if key in ("scope", "status", "original_square") or value is None:
            continue
        if key == "required_coverage":
            a, b = value
            value = a if a == b else f"about {float(b):.12g} (exact interval in --json)"
        if isinstance(value, F):
            value = f"{value} ({float(value):.9g})"
        print(key.replace("_", " "), value)
    if "required_coverage" in r and r["required_coverage"] is None:
        print("Even full coverage at this loss does not suffice for these bounds.")
    if args.powers:
        print("The power bound allows logarithmic factors and requires M tending to infinity.")
    elif r["status"] == "inconsistent_bounds":
        print("The proposed repair and loss cannot hold on the same population.")
    else:
        print("Prove these estimates together on the required population at arbitrarily large deadlines.")


if __name__ == "__main__":
    main()
