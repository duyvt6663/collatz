#!/usr/bin/env python3
"""Negative controls for sec21_23_check.py: each changed number or rule must make the check fail.

Usage: python3 sec21_23_controls.py      (copies are written to a temporary folder and run side by side)
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHANGES = [
    ("Lemma 21.6: 7315 quadruples changed to 7316",
     '"3/8": (Fr(667, 6336), 18, 7315)', '"3/8": (Fr(667, 6336), 18, 7316)'),
    ("display (21.10): the coefficient w = 90 changed to 60",
     'dict(A=9, B=9, a=36, b=22, c=2, w=90)', 'dict(A=9, B=9, a=36, b=22, c=2, w=60)'),
    ("the 3/8 test: equality counted as a failure",
     'return 8 * fav >= 3 * size if name == "3/8"', 'return 8 * fav > 3 * size if name == "3/8"'),
    ("Theorem 21.1: the constant 0.379116 changed to 0.379115",
     'assert alpha < Fr(379116, 10 ** 6)', 'assert alpha < Fr(379115, 10 ** 6)'),
    ("Section 22.1: the entry 110 of the table changed to 111",
     'assert rows == {3: (102, 52, 110, 40)', 'assert rows == {3: (102, 52, 111, 40)'),
    ("Section 23.4: the bound 7748/1089 changed to 7747/1089",
     "r['DeltaP'] + 2 * r['Uall'] == Fr(7748, 1089)", "r['DeltaP'] + 2 * r['Uall'] == Fr(7747, 1089)"),
    ("Theorem 23.3, the example: H = 104 changed to 105",
     "== (60, 59, 760, 748, 49, 49, 104)", "== (60, 59, 760, 748, 49, 49, 105)"),
    ("Theorem 23.3: the exceptional term E_r left out of display (23.7)",
     "assert I - A - Er <= CV - H", "assert I - A <= CV - H"),
    ("Proposition 23.6: b_17 = 79967 changed to 79968",
     "assert bt[17] == 79967", "assert bt[17] == 79968"),
]

if __name__ == "__main__":
    src = open(os.path.join(HERE, "sec21_23_check.py")).read()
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
