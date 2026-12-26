#!/usr/bin/env python3
"""Negative controls for sec24_check.py: each changed number or rule must make the check fail.

Usage: python3 sec24_controls.py      (copies are written to a temporary folder and run side by side)
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHANGES = [
    ("Lemma 24.4: 28336 cases changed to 28337",
     'want = {"17/50": (21, 28336), "3/8": (13, 4550)}', 'want = {"17/50": (21, 28337), "3/8": (13, 4550)}'),
    ("Section 24.2: the coefficient f = 7 of the test 17/50 changed to 6",
     'COEF2 = {"17/50": (Fr(183, 40), Fr(177, 40), 7)', 'COEF2 = {"17/50": (Fr(183, 40), Fr(177, 40), 6)'),
    ("Corollary 24.6: the bound 5.693397 on D_2 changed to 5.693396",
     '("17/50", 2): "5.693397"', '("17/50", 2): "5.693396"'),
    ("Lemma 24.1: the deficit P_i made larger by one",
     "Pi = max(si - gi - lmax, 0); hi = gi + Pi; l = si - hi", "Pi = max(si - gi - lmax + 1, 0); hi = gi + Pi; l = si - hi"),
    ("Lemma 24.5: the bound 0.080691 changed to 0.080690",
     "assert Fr(80690, 10 ** 6) < main < Fr(80691, 10 ** 6)", "assert Fr(80689, 10 ** 6) < main < Fr(80690, 10 ** 6)"),
    ("Lemma 24.5: the odd update made smaller by one part in a thousand",
     "self.odd = [self.round_up((g + 1) * (3 * F + 1) / (2 * F)) for g in self.val]",
     "self.odd = [self.round_up((g + 1) * Fr(3, 2) * Fr(999, 1000)) for g in self.val]"),
    ("display (24.5): 2870 cases changed to 2871",
     'want = {"17/50": (20, 2870), "3/8": (23, 4324)}', 'want = {"17/50": (20, 2871), "3/8": (23, 4324)}'),
    ("Theorem 24.8: the entry 0.001819 of the table changed to 0.001820",
     '("17/50", "4", 2, "0.001819")', '("17/50", "4", 2, "0.001820")'),
    ("Corollary 24.10: the coefficient f = 6.28 changed to 6.27",
     "a, cc, tau, f = Fr(9, 2), Fr(1, 4), Fr(234, 100), Fr(628, 100)", "a, cc, tau, f = Fr(9, 2), Fr(1, 4), Fr(234, 100), Fr(627, 100)"),
    ("Section 24.1, the example: the first meeting time 15 changed to 14",
     "assert (meet(465, 473), meet(513, 473)) == (15, 19)", "assert (meet(465, 473), meet(513, 473)) == (14, 19)"),
]

if __name__ == "__main__":
    src = open(os.path.join(HERE, "sec24_check.py")).read()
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
