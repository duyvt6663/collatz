#!/usr/bin/env python3
"""Negative controls for sec12_16_check.py: each changed number or rule must make the check fail.

Usage: python3 sec12_16_controls.py      (copies are written to a temporary folder and run side by side)
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHANGES = [
    ("Proposition 13.4, ordered mates at 427: 99 changed to 98",
     '("with containing groups", cont, 427, 43, 99, 7220)', '("with containing groups", cont, 427, 43, 98, 7220)'),
    ("Proposition 13.4, lower end of the root interval: 3437 changed to 3436",
     '(L[g.root], U[g.root]) == (3437, 7220)', '(L[g.root], U[g.root]) == (3436, 7220)'),
    ("Proposition 16.1, row 3: total 4556 changed to 4557",
     'w[3] = witness(order_by(alt[(y, "both")], {1: 22, 2: 24}), {1: 22, 2: 24}, 4556)',
     'w[3] = witness(order_by(alt[(y, "both")], {1: 22, 2: 24}), {1: 22, 2: 24}, 4557)'),
    ("Proposition 16.1, row 1: increasing order in place of the stated order",
     'w[1] = witness(sorted(D1, key=lambda z: (z % 14, z)), {1: 22}, 7817)', 'w[1] = witness(sorted(D1), {1: 22}, 7817)'),
    ("Section 16.2, the 178 units for 57485: 177 and 178 changed to 176 and 177",
     'assert lhs(177) > Fr(22001, 1000) and lhs(178) < Fr(21998, 1000)', 'assert lhs(176) > Fr(22001, 1000) and lhs(177) < Fr(21998, 1000)'),
    ("Proposition 16.3, alpha_0: numerator larger by 2",
     'Fr(3952453366989886117, 3951802023409832922)', 'Fr(3952453366989886119, 3951802023409832922)'),
    ("display (11.4): 216 changed to 215 in every capacity",
     'self.raw = [625 * f - 216 * len(m)', 'self.raw = [625 * f - 215 * len(m)'),
]

if __name__ == "__main__":
    src = open(os.path.join(HERE, "sec12_16_check.py")).read()
    with tempfile.TemporaryDirectory() as tmp:
        runs = []
        for i, (what, old, new) in enumerate(CHANGES):
            assert src.count(old) == 1, what
            path = os.path.join(tmp, f"control{i}.py"); open(path, "w").write(src.replace(old, new))
            runs.append((what, subprocess.Popen([sys.executable, path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)))
        bad = 0
        for what, proc in runs:
            out = proc.communicate()[0]; failed = proc.returncode != 0 and "all checks passed" not in out
            last = out.strip().splitlines()[-1] if out.strip() else ""
            print(("fails as it should: " if failed else "NOT DETECTED: ") + what + "  [" + last[:60] + "]"); bad += not failed
    print("all %d controls fail as they should" % len(CHANGES) if not bad else "%d controls were not detected" % bad)
    sys.exit(1 if bad else 0)
