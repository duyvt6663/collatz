#!/usr/bin/env python3
"""Negative controls for sec17_20_check.py: each changed number or rule must make the check fail.

Usage: python3 sec17_20_controls.py      (copies are written to a temporary folder and run side by side; a few minutes)
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHANGES = [
    ("Theorem 19.2, the table: 80160 prefixes changed to 80161",
     "3: (80160, 48, 0, 51)}", "3: (80161, 48, 0, 51)}"),
    ("Theorem 19.2: the coefficient 19 changed to 20 in 54 f - 19 N (first use)",
     "cnt[ph] += 1; D = 54 * max(cnt) - 19 * N; checked += 1", "cnt[ph] += 1; D = 54 * max(cnt) - 20 * N; checked += 1"),
    ("Corollary 18.2: the bound 2.071082 on S changed to 2.071081",
     "assert S < Fr(2071082, 10 ** 6)", "assert S < Fr(2071081, 10 ** 6)"),
    ("Theorem 18.1: the factor 3/2 in display (18.3) changed to 2",
     "assert Abar == Fr(3, 2) / self.S * (1 - L + B)", "assert Abar == Fr(2) / self.S * (1 - L + B)"),
    ("Section 20, the example at t = 9: numerator 1177/50 changed to 1178/50",
     "assert num == Fr(1177, 50)", "assert num == Fr(1178, 50)"),
    ("Corollary 20.7: eta_0 = 0.0007772374 changed to 0.0007772375",
     "eta0 = Fr(7772374, 10 ** 10)", "eta0 = Fr(7772375, 10 ** 10)"),
    ("Lemma 19.1: the order of the vectors read from a_1 upwards instead of from a_r downwards",
     "        for l in range(B // W(i) + 1): rec(i - 1, B - l * W(i), (l,) + tail)\n    rec(r, A, ()); return out",
     "        for l in range(B // W(i) + 1): rec(i - 1, B - l * W(i), (l,) + tail)\n    rec(r, A, ()); return sorted(out, key=lambda a: a[1:])"),
    ("Section 17, the example at time 17: the capacity 286 changed to 285",
     "assert Kd == [286, 95, 31, 10]", "assert Kd == [285, 95, 31, 10]"),
]

if __name__ == "__main__":
    src = open(os.path.join(HERE, "sec17_20_check.py")).read()
    with tempfile.TemporaryDirectory() as tmp:
        runs = []
        env = dict(os.environ, PYTHONPATH=HERE + os.pathsep + os.environ.get("PYTHONPATH", ""))
        for i, (what, old, new) in enumerate(CHANGES):
            assert src.count(old) == 1, what
            path = os.path.join(tmp, f"control{i}.py"); open(path, "w").write(src.replace(old, new))
            runs.append((what, subprocess.Popen([sys.executable, path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)))
        bad = 0
        for what, proc in runs:
            out = proc.communicate()[0]; failed = proc.returncode != 0 and "all checks passed" not in out
            last = out.strip().splitlines()[-1] if out.strip() else ""
            print(("fails as it should: " if failed else "NOT DETECTED: ") + what + "  [" + last[:50] + "]"); bad += not failed
    print("all %d controls fail as they should" % len(CHANGES) if not bad else "%d controls were not detected" % bad)
    sys.exit(1 if bad else 0)
