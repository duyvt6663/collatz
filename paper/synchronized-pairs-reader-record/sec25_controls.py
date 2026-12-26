#!/usr/bin/env python3
"""Negative controls for sec25_check.py: each changed number or rule must make the check fail.

Usage: python3 sec25_controls.py      (copies are written to a temporary folder and run four at a time)
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHANGES = [
    ("display (25.1): 4 A_i changed to 3 A_i",
     "assert tot == 4 * A + q - 1 and A >= 0; tot += q; n += 1", "assert tot == 3 * A + q - 1 and A >= 0; tot += q; n += 1"),
    ("Proposition 25.1: the constant 3.271 changed to 3.270",
     "coef = 3 * s3 * B / 2; assert coef < mp.mpf('3.271')", "coef = 3 * s3 * B / 2; assert coef < mp.mpf('3.270')"),
    ("Section 25.1, the example: the bound 0.0441 changed to 0.0440",
     "assert mp.mpf('0.0440') < here < mp.mpf('0.0441')", "assert mp.mpf('0.0439') < here < mp.mpf('0.0440')"),
    ("Section 25.2: the weight w_b changed to 2^k (k+1)(k+3)",
     "def wb(b): k = bl(b) - 1; return 2 ** k * (k + 1) * (k + 2)", "def wb(b): k = bl(b) - 1; return 2 ** k * (k + 1) * (k + 3)"),
    ("Theorem 25.2: one source label for a destination on the cycle, in place of the time plus one",
     "assert len(src) <= i + 1 and len({e[1] for e in src}) == len(src)", "assert len(src) <= 1 and len({e[1] for e in src}) == len(src)"),
    ("Corollary 25.3: the indicator payment 148 changed to 147",
     "assert short <= 1480; need = max(need, short)", "assert short <= 1470; need = max(need, short)"),
    ("Corollary 25.3: the bound 4.9642 on the bracket changed to 4.9641",
     "assert Fr(49641, 10 ** 4) < bracket < Fr(49642, 10 ** 4)", "assert Fr(49640, 10 ** 4) < bracket < Fr(49641, 10 ** 4)"),
    ("Corollary 25.3: the cost ceiling 4.427943 changed to 4.427942",
     '(Fr(0), Fr(88, 81), 25, 2, "4.427943")', '(Fr(0), Fr(88, 81), 25, 2, "4.427942")'),
    ("Corollary 25.3: the entry 0.00091 of the table changed to 0.00092",
     '(0, Fr(225, 100), 8, "0.00091")', '(0, Fr(225, 100), 8, "0.00092")'),
    ("Corollary 25.3: the payment D = 64 of the second row changed to 63",
     '(Fr(3, 10), Fr(23, 20), 64, 3, "4.460335")', '(Fr(3, 10), Fr(23, 20), 63, 3, "4.460335")'),
    ("Lemma 25.4: the divisor 8 in h_u changed to 4 in the exact rule",
     "hs = [Fr(1, 2 ** ((FL3[J[i + u] - J[i]] - u) // 8)) for u in range(r + 1)]",
     "hs = [Fr(1, 2 ** ((FL3[J[i + u] - J[i]] - u) // 4)) for u in range(r + 1)]"),
    ("Lemma 25.4: the factor 4 of the rule (25.7) changed to 8 in the exact rule",
     "return d >= Dg and 4 * 2 ** ((d - Dg) // 4) * theta >= lam", "return d >= Dg and 8 * 2 ** ((d - Dg) // 4) * theta >= lam"),
    ("Lemma 25.4: D_g without the term 4 ceil(log2(g + 1)) in the exact rule",
     "def Dg_of(D, g): return D + g + 4 * bl(g)", "def Dg_of(D, g): return D + g"),
    ("Lemma 25.4: the constant 23 changed to 22",
     "assert coef < 23", "assert coef < 22"),
    ("Theorem 25.5: the exponent 2.590578 changed to 2.590579",
     "assert trunc(alpha, 6) == 2590578", "assert trunc(alpha, 6) == 2590579"),
    ("Theorem 25.7: the exponent 0.923839 changed to 0.923838",
     "assert trunc(nu, 6) == 923839 and", "assert trunc(nu, 6) == 923838 and"),
    ("Proposition 25.8: the time constant 2.19 changed to 2.20",
     "(Fr(207999, 10 ** 5), Fr(219, 100))", "(Fr(207999, 10 ** 5), Fr(220, 100))"),
    ("Proposition 25.8: the threshold 0.00046154 changed to 0.00046155",
     "assert Fr(46154, 10 ** 8) < need < Fr(46155, 10 ** 8)", "assert Fr(46155, 10 ** 8) < need < Fr(46156, 10 ** 8)"),
    ("Theorem 25.9: the payment 20 changed to 19",
     "+ (20 if small else 0))", "+ (19 if small else 0))"),
    ("Theorem 25.9: the cost 4.780023 changed to 4.780022",
     '(Fr(205, 100), 16, 4, "4.780023", "0.000021", "0.0000049")', '(Fr(205, 100), 16, 4, "4.780022", "0.000021", "0.0000049")'),
    ("Section 25.8: the quota (F - 17U/33)_+ changed to (F - 16U/33)_+",
     "assert sum(f[v] for v in Bs) == max(F - Fr(17, 33) * U, 0)", "assert sum(f[v] for v in Bs) == max(F - Fr(16, 33) * U, 0)"),
    ("Section 25.9, first example: the list member 697 changed to 698",
     "[684, 685, 686, 689, 690, 691, 694, 695, 697, 706, 707]", "[684, 685, 686, 689, 690, 691, 694, 695, 698, 706, 707]"),
    ("Section 25.9, first example: the third fraction 2/3 changed to 1/2",
     "assert fr == [Fr(1, 2), Fr(1, 2), Fr(2, 3), Fr(1, 2)]", "assert fr == [Fr(1, 2), Fr(1, 2), Fr(1, 2), Fr(1, 2)]"),
    ("Section 25.9, second example: the label sizes 2, 1, 1, 2 changed to 2, 1, 1, 1",
     "assert len(set(labels)) == 4 and sizes == [2, 1, 1, 2]", "assert len(set(labels)) == 4 and sizes == [2, 1, 1, 1]"),
]

if __name__ == "__main__":
    src = open(os.path.join(HERE, "sec25_check.py")).read()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, PYTHONPATH=HERE + os.pathsep + os.environ.get("PYTHONPATH", "")); bad = 0
        for i, (what, old, new) in enumerate(CHANGES): assert src.count(old) == 1, what
        for lo in range(0, len(CHANGES), 4):
            runs = []
            for i, (what, old, new) in list(enumerate(CHANGES))[lo:lo + 4]:
                path = os.path.join(tmp, f"control{i}.py"); open(path, "w").write(src.replace(old, new))
                runs.append((what, subprocess.Popen([sys.executable, path], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)))
            for what, proc in runs:
                out = proc.communicate()[0]; failed = proc.returncode != 0 and "all checks passed" not in out
                last = out.strip().splitlines()[-1] if out.strip() else ""
                print(("fails as it should: " if failed else "NOT DETECTED: ") + what + "  [" + last[:50] + "]", flush=True); bad += not failed
    print("all %d controls fail as they should" % len(CHANGES) if not bad else "%d controls were not detected" % bad)
    sys.exit(1 if bad else 0)
