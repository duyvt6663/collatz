#!/usr/bin/env python3
"""Kill test for a Collatz route: would a fake sequence pass your test too?

Before committing to a route, hand its key test to this script. It runs the test on
real 3n+1 data and on adversaries that are known not to be 3n+1 counterexamples:
shuffled and synthetic parity sequences, chains of genuine pieces with broken links,
the 3n-1 map and 3n+k maps (which have real cycles) and rational "cycles" whose start
is not an integer. If an adversary passes, the test cannot tell real 3n+1 behaviour
apart from it, so it cannot be what rules out a counterexample.

    python3 -I -B tools/kill_test.py --test my_test.py:test           # trajectories
    python3 -I -B tools/kill_test.py --on cycle --expr "lambda c: ..."  # cycles
    python3 -I -B tools/kill_test.py maxgain --gap .01743 --gain 9.3e-11
    python3 -I -B tools/kill_test.py history                          # calibration

Standard library only, Python 3.10 or later, offline. See
.agents/skills/collatz-kill-test/SKILL.md for when to run it.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import math
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

LOG3 = math.log2(3)

FAMILIES = {
    "real": "real 3n+1 trajectory stretches from random large odd starts (the reference)",
    "shuffled": "the same parity steps as a real stretch, in random order, run from the same start "
                "(values follow the formulas, so they stop being integers)",
    "rearranged": "a real stretch cut into blocks of about sqrt(n) steps and the blocks reordered "
                  "(each block is locally genuine, the order is not)",
    "synthetic": "random parity steps with the same odd-step density as a real stretch, run from the same start",
    "broken-link": "genuine 3n+1 pieces chained end to start with an off-by-one jump every sqrt(n) steps "
                   "(every step is legal except the joins, which do not compose)",
    "rational": "a periodic orbit of the 3n+1 formulas whose start is a fraction, not an integer (a fake cycle)",
    "mirror": "the 3n-1 map, which is 3n+1 on negative numbers and has real cycles through 1, 5 and 17",
    "other-rule": "3n+k maps (k = 5, 7, 11, 13, ...), which have real nontrivial cycles",
}
TRAJECTORY_FAMILIES = ("shuffled", "rearranged", "synthetic", "broken-link", "rational", "mirror", "other-rule")
CYCLE_FAMILIES = ("rational", "mirror", "other-rule")
OTHER_K = (5, 7, 11, 13, 17, 19, 23, 25)


def _log2(x) -> float:
    if isinstance(x, Fraction):
        if x == 0:
            return float("-inf")
        return math.log2(abs(x.numerator)) - math.log2(x.denominator)
    return math.log2(abs(x)) if x else float("-inf")


def _clean(x):
    if isinstance(x, Fraction) and x.denominator == 1:
        return int(x.numerator)
    return x


class Orbit:
    """What a candidate test receives.

    values  x_0 .. x_n (ints, or Fractions where the object is not integral). For a
            cycle, one period x_0 .. x_{n-1}.
    parity  p_0 .. p_{n-1}: 1 where the step used (a*x + k)/2, 0 where it used x/2.
    a, k    the map's rule (3, 1 for Collatz; 3, -1 for the mirror; 3, k for other rules).
    family  "real", "shuffled", ... (do not branch on it; it is for reports).
    """

    def __init__(self, family, name, values, parity, a=3, k=1, cycle=False):
        self.family = family
        self.name = name
        self.values = [_clean(v) for v in values]
        self.parity = list(parity)
        self.a = a
        self.k = k
        self.cycle = cycle
        self._logs = None

    @property
    def n(self) -> int:
        return len(self.parity)

    @property
    def odd(self) -> int:
        return sum(self.parity)

    @property
    def logs(self) -> list:
        """log2 |x_t| as floats (heights)."""
        if self._logs is None:
            self._logs = [_log2(v) for v in self.values]
        return self._logs

    @property
    def odd_times(self) -> list:
        return [t for t, p in enumerate(self.parity) if p]

    def step(self, x):
        """This object's own map on an integer; None on a non-integer."""
        if not isinstance(x, int):
            return None
        return (self.a * x + self.k) // 2 if x % 2 else x // 2

    def local_minima(self) -> int:
        """For a cycle: the number of odd values entered from an even step (m in m-cycle)."""
        vs = self.values
        return sum(1 for i, p in enumerate(self.parity) if p and self.parity[i - 1] == 0) if vs else 0

    def __repr__(self):
        return f"Orbit({self.family}:{self.name}, n={self.n}, odd={self.odd})"


def run_map(x: int, n: int, a: int = 3, k: int = 1):
    values, parity = [x], []
    for _ in range(n):
        p = x % 2
        x = (a * x + k) // 2 if p else x // 2
        values.append(x)
        parity.append(p)
    return values, parity


def run_formal(x0, parity, a: int = 3, k: int = 1):
    """Apply the step formulas in the given order, whatever the parity of the value."""
    x = Fraction(x0)
    values = [x]
    for p in parity:
        x = (a * x + k) / 2 if p else x / 2
        values.append(x)
    return values


def affine(word, a: int = 3, k: int = 1):
    """The composite x -> (A x + C) / D of a parity word, as integers (A, C, D)."""
    A, C, D = 1, 0, 1
    for p in word:
        if p:
            A, C = a * A, a * C + k * D
        D *= 2
    return A, C, D


def _odd_start(rng: random.Random, bits: int) -> int:
    return rng.getrandbits(bits - 1) | (1 << (bits - 1)) | 1


def trajectory_samples(samples: int = 16, length: int = 600, bits: int = 256, seed: int = 1):
    """Real stretches and every adversary family, deterministic for a seed."""
    rng = random.Random(seed)
    block = max(2, math.isqrt(length))
    out = {f: [] for f in ("real",) + TRAJECTORY_FAMILIES}
    for i in range(samples):
        x0 = _odd_start(rng, bits)
        values, parity = run_map(x0, length)
        out["real"].append(Orbit("real", f"real-{i}", values, parity))

        shuffled = parity[:]
        rng.shuffle(shuffled)
        out["shuffled"].append(Orbit("shuffled", f"shuffled-{i}", run_formal(x0, shuffled), shuffled))

        blocks = [parity[j:j + block] for j in range(0, length, block)]
        rng.shuffle(blocks)
        moved = [p for b in blocks for p in b]
        out["rearranged"].append(Orbit("rearranged", f"rearranged-{i}", run_formal(x0, moved), moved))

        density = sum(parity) / length
        synth = [1 if rng.random() < density else 0 for _ in range(length)]
        out["synthetic"].append(Orbit("synthetic", f"synthetic-{i}", run_formal(x0, synth), synth))

        x, bvals, bpar = x0, [x0], []
        for t in range(length):
            if t and t % block == 0:
                x += 1  # the broken link: continue from a neighbour, not from x
            p = x % 2
            x = (3 * x + 1) // 2 if p else x // 2
            bvals.append(x)
            bpar.append(p)
        out["broken-link"].append(Orbit("broken-link", f"broken-{i}", bvals, bpar))

        word = _rational_word(parity, rng)
        A, C, D = affine(word)
        start = Fraction(C, D - A)
        reps = -(-length // len(word))
        rpar = (word * reps)[:length]
        out["rational"].append(Orbit("rational", f"rational-{i}", run_formal(start, rpar), rpar))

        m0 = _odd_start(rng, bits)
        mv, mp = run_map(m0, length, 3, -1)
        out["mirror"].append(Orbit("mirror", f"mirror-{i}", mv, mp, 3, -1))

        k = OTHER_K[i % len(OTHER_K)]
        o0 = _odd_start(rng, bits)
        ov, op = run_map(o0, length, 3, k)
        out["other-rule"].append(Orbit("other-rule", f"3n+{k}-{i}", ov, op, 3, k))
    return out


def _rational_word(parity, rng: random.Random):
    """A word from a real stretch whose rational cycle is positive and not an integer."""
    for size in range(min(len(parity), 97), 3, -1):
        word = parity[:size]
        A, C, D = affine(word)
        if D > A and C % (D - A):
            return word
    return [1, 0, 0]


def find_cycles(a: int, k: int, limit: int):
    seen, cycles = set(), []
    for start in range(1, limit):
        x, path = start, []
        index = {}
        while x not in index and x not in seen and len(path) < 10000 and 0 < x < 10**12:
            index[x] = len(path)
            path.append(x)
            x = (a * x + k) // 2 if x % 2 else x // 2
        seen.update(path)
        if x in index:
            cyc = path[index[x]:]
            j = cyc.index(min(cyc))
            cycles.append(cyc[j:] + cyc[:j])
    return cycles


def cycle_samples(samples: int = 16, seed: int = 1):
    rng = random.Random(seed)
    out = {"real": [], "rational": [], "mirror": [], "other-rule": []}

    def as_orbit(family, name, cyc, a, k):
        return Orbit(family, name, cyc, [x % 2 for x in cyc], a, k, cycle=True)

    out["real"].append(as_orbit("real", "trivial 1-2", [1, 2], 3, 1))
    for cyc in find_cycles(3, -1, 2000):
        if len(cyc) > 1:  # 1 -> 1 is the mirror's trivial fixed point
            out["mirror"].append(as_orbit("mirror", f"3n-1 cycle through {cyc[0]}", cyc, 3, -1))
    for k in OTHER_K:
        for cyc in find_cycles(3, k, 3000):
            if any(x % k for x in cyc) and len(cyc) > 1:
                out["other-rule"].append(as_orbit("other-rule", f"3n+{k} cycle through {cyc[0]}", cyc, 3, k))
    out["other-rule"] = sorted(out["other-rule"], key=lambda o: (o.n, o.values[0]))[:samples]
    while len(out["rational"]) < samples:
        size = rng.randrange(6, 90)
        word = [1 if rng.random() < 0.55 else 0 for _ in range(size)]
        A, C, D = affine(word)
        if D <= A or C % (D - A) == 0:
            continue
        start = Fraction(C, D - A)
        vals = run_formal(start, word)[:-1]
        out["rational"].append(Orbit("rational", f"rational period {size}", vals, word, cycle=True))
    return out


def _call(test, obj):
    try:
        value = test(obj)
    except Exception as exc:  # a crash on a fake counts as "did not pass", but is reported
        return ("error", f"{type(exc).__name__}: {exc}")
    if isinstance(value, bool) or value is None:
        return ("bool", bool(value))
    if isinstance(value, (int, float, Fraction)):
        return ("number", float(value))
    raise SystemExit(f"the test must return True/False or a number, got {type(value).__name__}")


def evaluate(test, data, on: str = "trajectory", share: float = 0.5, name: str = "test"):
    started = time.perf_counter()
    results = {f: [_call(test, o) for o in objs] for f, objs in data.items()}
    kinds = {r[0] for rs in results.values() for r in rs if r[0] != "error"}
    if kinds == {"bool", "number"}:
        raise SystemExit("the test returned both booleans and numbers; return one kind")
    mode = "number" if "number" in kinds else "bool"
    report = {"test": name, "on": on, "mode": mode, "share": share, "families": []}
    real = results.get("real", [])
    band = None
    if mode == "number":
        if on == "cycle":
            raise SystemExit("cycle tests must return True/False (there is no real nontrivial cycle to calibrate on)")
        nums = [v for k, v in real if k == "number"]
        if not nums:
            raise SystemExit("the test crashed on every real stretch")
        lo, hi = min(nums), max(nums)
        pad = 0.05 * (hi - lo) if hi > lo else 1e-12 * max(1.0, abs(hi))
        band = (lo - pad, hi + pad)
        report["band"] = list(band)

    def passed(r):
        if r[0] == "bool":
            return r[1]
        if r[0] == "number":
            return band[0] <= r[1] <= band[1]
        return False

    real_pass = sum(passed(r) for r in real)
    report["real"] = {"passed": real_pass, "total": len(real),
                      "errors": [r[1] for r in real if r[0] == "error"][:3]}
    flagged = []
    for fam in (CYCLE_FAMILIES if on == "cycle" else TRAJECTORY_FAMILIES):
        rs = results.get(fam, [])
        if not rs:
            continue
        p = sum(passed(r) for r in rs)
        errs = [r[1] for r in rs if r[0] == "error"]
        row = {"family": fam, "passed": p, "total": len(rs), "flagged": p >= share * len(rs) and p > 0,
               "explain": FAMILIES[fam], "errors": errs[:2]}
        if mode == "number":
            row["values"] = [round(r[1], 6) for r in rs if r[0] == "number"][:4]
        if row["flagged"]:
            flagged.append(fam)
        report["families"].append(row)
    report["flagged"] = flagged
    report["verdict"] = "dead" if flagged else "survives"
    report["seconds"] = round(time.perf_counter() - started, 3)
    return report


def render(report) -> str:
    on = report["on"]
    real = report["real"]
    lines = [f"kill test: {report['test']} on {'cycles' if on == 'cycle' else 'trajectory stretches'} ({report['mode']} result)"]
    if on == "trajectory":
        what = "real 3n+1 stretches"
        if report["mode"] == "number":
            lo, hi = report["band"]
            what += f" (their values span {lo:.6g} .. {hi:.6g}; a fake 'passes' inside that span)"
        lines.append(f"  {what}: {real['passed']}/{real['total']} pass")
        if report["mode"] == "bool" and real["passed"] < real["total"] / 2:
            lines.append("  note: your test rejects most real stretches. Fine if it is a property only a "
                         "counterexample must have; then read the rows below as 'this fake has it too'.")
    else:
        lines.append(f"  trivial 3n+1 cycle 1-2: {'passes' if real['passed'] else 'fails'} (shown for reference)")
    if real["errors"]:
        lines.append(f"  crashed on real data: {real['errors'][0]}")
    dead = [r for r in report["families"] if r["flagged"]]
    alive = [r for r in report["families"] if not r["flagged"]]
    if dead:
        lines.append("  DEAD: these fakes pass, so the test cannot tell 3n+1 apart from them:")
        for r in dead:
            lines.append(f"    {r['family']:<12} {r['passed']}/{r['total']} pass - {r['explain']}")
        lines.append("  Record this as the route's kill (a dead_end or decision item), or change the test so it "
                     "uses what the fakes lack: every exact step, integrality, the +1 sign.")
    else:
        lines.append("  SURVIVES: no fake passes. This is a necessary check, not evidence the route works.")
    if alive:
        lines.append("  separates: " + ", ".join(f"{r['family']} {r['passed']}/{r['total']}" for r in alive))
    errs = [(r["family"], r["errors"][0]) for r in report["families"] if r["errors"]]
    for fam, err in errs[:2]:
        lines.append(f"  crashed on {fam} (counted as not passing): {err}")
    lines.append(f"  {report['seconds']} s. --json for the full report.")
    return "\n".join(lines)


def load_test(spec: str | None, expr: str | None):
    if expr:
        env = {"math": math, "Fraction": Fraction, "LOG3": LOG3, "affine": affine}
        return eval(expr, env), expr if len(expr) < 60 else expr[:57] + "..."
    if not spec:
        raise SystemExit("give --test path.py[:function] or --expr 'lambda s: ...'")
    path, _, func = spec.partition(":")
    func = func or "test"
    module_spec = importlib.util.spec_from_file_location("candidate_test", path)
    if module_spec is None or module_spec.loader is None:
        raise SystemExit(f"cannot load {path}")
    module = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(module)
    if not hasattr(module, func):
        raise SystemExit(f"{path} has no function {func}")
    return getattr(module, func), f"{Path(path).name}:{func}"


def max_gain(gap: float, gain: float | None = None, expr: str | None = None, over: str | None = None,
             uses: float = 1.0, min_share: float = 0.01):
    """Best case a route can buy against the remaining gap."""
    if gap <= 0:
        raise SystemExit("--gap must be positive")
    where = None
    if expr:
        if not over:
            raise SystemExit("--gain-expr needs --over name=lo:hi")
        name, _, rng = over.partition("=")
        lo, _, hi = rng.partition(":")
        lo, hi = float(lo), float(hi)
        env = {k: getattr(math, k) for k in dir(math) if not k.startswith("_")}
        best = None
        for i in range(2001):
            v = lo + (hi - lo) * i / 2000
            env[name.strip()] = v
            g = float(eval(expr, {"__builtins__": {}}, env))
            if best is None or g > best:
                best, where = g, v
        gain = best
    if gain is None:
        raise SystemExit("state the most this route could ever gain: --gain X, or --gain-expr EXPR --over p=lo:hi")
    total = gain * uses
    share = total / gap
    if total <= 0:
        verdict = "dead"
    elif share < min_share:
        verdict = "dead"
    elif total >= gap:
        verdict = "could close"
    else:
        verdict = "partial"
    return {"gap": gap, "best_gain": gain, "uses": uses, "best_total": total, "share_of_gap": share,
            "needed_uses": (gap / gain) if gain > 0 else None, "at": where, "min_share": min_share,
            "verdict": verdict}


def render_gain(r) -> str:
    at = f" (at {r['at']:.6g})" if r["at"] is not None else ""
    head = (f"max gain: best case {r['best_total']:.3g}{at} against a gap of {r['gap']:.6g} "
            f"= {r['share_of_gap']:.3g} of the gap")
    if r["verdict"] == "dead":
        need = f"; it would take {r['needed_uses']:.3g} such gains" if r["needed_uses"] else ""
        tail = (f"DEAD: below {r['min_share']:.0%} of the gap{need}. Drop the route or find a form "
                "that scales with the gap.")
    elif r["verdict"] == "could close":
        tail = "could close the gap if the best case is reachable; that is now the thing to prove."
    else:
        tail = "partial: worth it only if a later step can close the rest; say which."
    return head + "\n  " + tail


def main(argv=None) -> int:
    argv = list(sys.argv[1:] if argv is None else argv)
    command = argv.pop(0) if argv and not argv[0].startswith("-") else "run"
    if command == "maxgain":
        p = argparse.ArgumentParser(prog="kill_test.py maxgain", description=max_gain.__doc__)
        p.add_argument("--gap", type=float, required=True, help="what is left to close, in the route's units")
        p.add_argument("--gain", type=float, help="the most the route could ever gain, as one number")
        p.add_argument("--gain-expr", help="the gain as a formula in one parameter, e.g. '0.5*d**2/(1+d)'")
        p.add_argument("--over", help="the parameter's range, e.g. d=0:0.01 (the formula's maximum is used)")
        p.add_argument("--uses", type=float, default=1.0, help="how many times the gain can be applied (default 1)")
        p.add_argument("--min-share", type=float, default=0.01, help="flag below this share of the gap (default .01)")
        p.add_argument("--json", action="store_true")
        a = p.parse_args(argv)
        r = max_gain(a.gap, a.gain, a.gain_expr, a.over, a.uses, a.min_share)
        print(json.dumps(r, indent=2) if a.json else render_gain(r))
        return 0
    if command == "history":
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import kill_test_history
        return kill_test_history.main(argv)
    if command != "run":
        print(f"unknown command {command}; use run (default), maxgain or history", file=sys.stderr)
        return 2
    p = argparse.ArgumentParser(prog="kill_test.py", description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--test", help="path.py[:function] (default function name: test)")
    p.add_argument("--expr", help="a lambda, e.g. \"lambda s: s.odd / s.n < 0.62\"")
    p.add_argument("--on", choices=("trajectory", "cycle"), default="trajectory",
                   help="trajectory: stretches of an orbit (escape, statistics); cycle: one period of a cycle")
    p.add_argument("--samples", type=int, default=16)
    p.add_argument("--length", type=int, default=600, help="steps per stretch")
    p.add_argument("--bits", type=int, default=256, help="size of the starting values")
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--share", type=float, default=0.5, help="a family counts as passing at this share (default .5)")
    p.add_argument("--json", action="store_true")
    a = p.parse_args(argv)
    started = time.perf_counter()
    test, name = load_test(a.test, a.expr)
    if a.on == "cycle":
        data = cycle_samples(a.samples, a.seed)
    else:
        data = trajectory_samples(a.samples, a.length, a.bits, a.seed)
    report = evaluate(test, data, a.on, a.share, name)
    report["seconds"] = round(time.perf_counter() - started, 3)
    print(json.dumps(report, indent=2, default=str) if a.json else render(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
