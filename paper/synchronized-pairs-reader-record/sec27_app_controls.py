#!/usr/bin/env python3
"""Negative controls for sec27_app_check.py: each changed number or rule must make the check fail.

Usage: python3 sec27_app_controls.py      (copies are written to a temporary folder and run four at a time, in quick mode)
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHANGES = [
    ("Section 27.1: S = 3 (A_H - A_b) changed to 2 (A_H - A_b)",
     "assert S == 3 * (A(H) - A(b))", "assert S == 2 * (A(H) - A(b))"),
    ("Theorem 27.1: blocks of 52 lags in place of 53",
     "BLOCK = 53", "BLOCK = 52"),
    ("Theorem 27.1: the bound 0.0031 on delta changed to 0.0030",
     "assert 2 ** 84 < 3 ** 53 and 3 ** 530000 < 2 ** 840031", "assert 2 ** 84 < 3 ** 53 and 3 ** 530000 < 2 ** 840030"),
    ("Theorem 27.1: the bound 0.965 changed to 0.964",
     "assert 2 ** 22 * 950 ** 1000 < 965 ** 1000", "assert 2 ** 22 * 950 ** 1000 < 964 ** 1000"),
    ("Theorem 27.1: the lag 17 of the first block changed to 16",
     "assert lag_of_block(1) == 17 and", "assert lag_of_block(1) == 16 and"),
    ("Theorem 27.1: the growth factor 1.9 changed to 2",
     "BETA = Fr(19, 10)", "BETA = Fr(2)"),
    ("Section 27.2, the example: the fraction 0.992 changed to 0.993",
     "Fr(992, 1000) < frac < Fr(993, 1000)", "Fr(993, 1000) < frac < Fr(994, 1000)"),
    ("Section 27.2: the periodic word with 17 odd steps in 26 in place of 27",
     "PER = 27;", "PER = 26;"),
    ("Corollary 27.2: a time in at most k candidate intervals, in place of k + 1",
     "assert max(cover) <= k + 1", "assert max(cover) <= k"),
    ("Corollary 27.2: s = k + k (m_0 + p) in place of k + (k + 1)(m_0 + p)",
     "<= k + (k + 1) * (m0 + len(pts))", "<= k + k * (m0 + len(pts))"),
    ("Corollary 27.2: the constant 3/4 of the second inequality changed to 3/8 in the example",
     "C * nu * s ** 2 > (3 * Ds / 4) ** 3)(k + (k + 1) * (m0 + p))", "C * nu * s ** 2 > (3 * Ds / 8) ** 3)(k + (k + 1) * (m0 + p))"),
    ("Corollary 27.2: 30 disagreements changed to 31 in the example",
     "k, p, ok = required(10 ** 10, 10 ** 18, 1, 30, 1)", "k, p, ok = required(10 ** 10, 10 ** 18, 1, 31, 1)"),
    ("Corollary 27.2: the required number 235 changed to 236",
     "assert (k, p) == (17, 235) and", "assert (k, p) == (17, 236) and"),
    ("Corollary 27.3: the share 2.5 per cent changed to 2.6 per cent",
     "Fr(35 - 10, 990) > Fr(25, 1000)", "Fr(35 - 10, 990) > Fr(26, 1000)"),
    ("Section 28.3: the displacement uniform on one value fewer",
     "list(range(-(k - i), k - i + 1))", "list(range(-(k - i), k - i))"),
    ("Theorem A.1: the bound 0.098 changed to 0.099",
     'assert 1 - mp.mpf(5) / 4 / (2 * ln2) > mp.mpf("0.098")', 'assert 1 - mp.mpf(5) / 4 / (2 * ln2) > mp.mpf("0.099")'),
    ("Theorem A.1: the mean beta / (2 ln 2) changed to beta / ln 2",
     "assert abs(avg - float(beta) / (2 * math.log(2))) < 1e-4 * float(beta)", "assert abs(avg - float(beta) / math.log(2)) < 1e-4 * float(beta)"),
    ("Theorem A.1: the weights 2^(j-1) in W changed to 2^j",
     "sum(2 ** (jj - 1) * (beta / 2 ** jj < Z <= beta)", "sum(2 ** jj * (beta / 2 ** jj < Z <= beta)"),
    ("Theorem A.2: h_1 = .48 changed to .49 in the first row",
     '"0.840": ("0.48", "0.76", "0.92", "0.99")', '"0.840": ("0.49", "0.76", "0.92", "0.99")'),
    ("Theorem A.2: the entry .139 changed to .140",
     '"0.840": ("0.139", "0.019", None)', '"0.840": ("0.140", "0.019", None)'),
    ("Theorem A.2: the blank entry replaced by a positive bound",
     '"0.840": ("0.139", "0.019", None)', '"0.840": ("0.139", "0.019", "0.001")'),
    ("Theorem A.2: the larger factor y on a wider range of r in the verification",
     "p = y if -2 <= r <= 53 * j else c", "p = y if -2 <= r <= 53 * j + 53 else c"),
    ("Theorem A.2: the exponent z lowered by 0.001 in the inequality for L",
     "< 2 ** int(zf * 10000)", "< 2 ** (int(zf * 10000) - 10)"),
    ("Theorem A.2: h_j lowered by 0.01 in the inequality y^h c^(1-h) > 1",
     "e1 = int(h * 100); assert", "e1 = int(h * 100) - 1; assert"),
    ("Theorem A.2: r without the term floor(delta o)",
     "r = r0 + 31 * o - 53 * e + int(mp.floor(dl * o))", "r = r0 + 31 * o - 53 * e"),
    ("Theorem A.2: the certificate rounded to four decimals in place of ten",
     "U = {LO + i: Fr(round(u * 10 ** 10), 10 ** 10) for i, u in enumerate(Uf)}", "U = {LO + i: Fr(round(u * 10 ** 4), 10 ** 4) for i, u in enumerate(Uf)}"),
    ("Display (A.3): theta = 3z / (3 - z) in place of 2z / (3 - z)",
     "th = 2 * zf / (3 - zf)", "th = 3 * zf / (3 - zf)"),
    ("Appendix B: the remainder bound without the factor 1 / (1 - z^2)",
     "((2 * k + 1) * (1 - zz ** 2))", "(2 * k + 1)"),
]

if __name__ == "__main__":
    src = open(os.path.join(HERE, "sec27_app_check.py")).read()
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, PYTHONPATH=HERE + os.pathsep + os.environ.get("PYTHONPATH", "")); bad = 0
        for i, (what, old, new) in enumerate(CHANGES): assert src.count(old) == 1, what
        for lo in range(0, len(CHANGES), 4):
            runs = []
            for i, (what, old, new) in list(enumerate(CHANGES))[lo:lo + 4]:
                path = os.path.join(tmp, f"control{i}.py"); open(path, "w").write(src.replace(old, new))
                runs.append((what, subprocess.Popen([sys.executable, path, "quick"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, env=env)))
            for what, proc in runs:
                out = proc.communicate()[0]; failed = proc.returncode != 0 and "all checks passed" not in out
                last = out.strip().splitlines()[-1] if out.strip() else ""
                print(("fails as it should: " if failed else "NOT DETECTED: ") + what + "  [" + last[:50] + "]", flush=True); bad += not failed
    print("all %d controls fail as they should" % len(CHANGES) if not bad else "%d controls were not detected" % bad)
    sys.exit(1 if bad else 0)
