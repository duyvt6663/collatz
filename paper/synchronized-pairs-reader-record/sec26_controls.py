#!/usr/bin/env python3
"""Negative controls for sec26_check.py: each changed number or rule must make the check fail.

Usage: python3 sec26_controls.py      (copies are written to a temporary folder and run four at a time, in quick mode)
"""
import os, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CHANGES = [
    ("Section 26.1: the first run bound pi_0 = 2 changed to 3",
     "def PI(r): return 2 if r == 0 else 2 * 3 ** (r - 1)", "def PI(r): return 3 if r == 0 else 2 * 3 ** (r - 1)"),
    ("Section 26.1: the testing segment through entry, in place of through the last vertex off the cycle",
     "word = parities(y, tb - 1) if tb > 0 else []", "word = parities(y, tb) if tb > 0 else []"),
    ("Section 26.1: the weights run through time H - 1 in place of H",
     "        if k <= H:\n", "        if k < H:\n"),
    ("Section 26.1: the quota threshold 17/33 changed to 16/33 in the weights",
     "f = sum(1 for m in mem if m in favs); return max(33 * f - 17 * (len(mem) - f), 0)",
     "f = sum(1 for m in mem if m in favs); return max(33 * f - 16 * (len(mem) - f), 0)"),
    ("Section 26.1: the multiplier test with c_i = 1 in place of i + 1",
     'c = i + 1 if (entry_branch and form != "q1") else 1', "c = 1"),
    ("Section 26.1: the multiplier test without the weight w_b",
     "if 8 ** i >= 27 ** b * L ** 3 * wb(b) * c: return False", "if 8 ** i >= 27 ** b * L ** 3 * c: return False"),
    ("Section 26.2: additions for the strict test without the extra one",
     "return max(1 + 17 * u // 33 - f, 0) if test", "return max(17 * u // 33 - f, 0) if test"),
    ("Section 26.2: additions for the weak test rounded down",
     "else max(-(-3 * u // 5) - f, 0)", "else max(3 * u // 5 - f, 0)"),
    ("Section 26.2: the frequency test from the first odd step in the direct search",
     "    while c < 2: c += y & 1; y = T(y); n += 1", "    while c < 1: c += y & 1; y = T(y); n += 1"),
    ("Section 26.2: the budget of a cell as a + b + d in place of max(a + b, d)",
     "c = max(a + b, need)", "c = a + b + need"),
    ("Theorem 26.2: U_H without the bound s_i + v_i <= floor(sqrt C)",
     "for v in range(0, min(rt - fr.s, bud // (2 * fr.s)) + 1):", "for v in range(0, bud // (2 * fr.s) + 1):"),
    ("Theorem 26.2: W_i without the quota ceiling",
     "W = min(P(v) + v, max(Fr(fr.f + v) - Fr(17 * fr.u, 33), 0))", "W = P(v) + v"),
    ("Section 26.3: the class recursion without splitting a fragment tree at the root",
     "opts = [(0, 1, 2, 3) if n.kids else (0, 1) for n in nodes]", "opts = [(0, 1) for n in nodes]"),
    ("Section 26.4: the table entry 5701/1089 changed to 5702/1089",
     "(14, 16, 6, (Fr(5701, 1089),) * 3)", "(14, 16, 6, (Fr(5702, 1089),) * 3)"),
    ("Theorem 26.4: rho = 257/250 changed to 103/100",
     "RHO = Fr(257, 250)", "RHO = Fr(103, 100)"),
    ("Theorem 26.4: the factor 8/7 on the sum over positive b changed to 1",
     "lo = RHO ** 3 * (Fr(1, 8 ** D) + Sn + Fr(8, 7) * Sp)", "lo = RHO ** 3 * (Fr(1, 8 ** D) + Sn + Sp)"),
    ("Corollary 26.5: the tail 1/(12 A^3) changed to 1/(13 A^3)",
     "tail = 1 / (12 * Fr(A) ** 3)", "tail = 1 / (13 * Fr(A) ** 3)"),
    ("Corollary 26.5: the bound 0.000621 on E changed to 0.000620",
     "Fr(621, 10 ** 6), Fr(39, 10 ** 6)", "Fr(620, 10 ** 6), Fr(40, 10 ** 6)"),
    ("Display (26.3): b = 0 and d >= D changed to d > D",
     "    if b == 0: return d >= D\n", "    if b == 0: return d > D\n"),
    ("Display (26.3): the threshold without the weight w_|b|",
     "rhs = A.numerator ** 3 * wb(abs(b))", "rhs = A.numerator ** 3"),
    ("Theorem 26.7: the starting value 18 changed to 17",
     "D6 = stages(eta, g, Fr(18), True)", "D6 = stages(eta, g, Fr(17), True)"),
    ("Theorem 26.7: bases through 19 even steps in place of 20",
     "bases = all_bases(20)", "bases = all_bases(19)"),
    ("Theorem 26.7: the residue 97 of n + 1 changed to 98",
     "part1 = sum(eta ** r * D6[(97 * 2 ** r - b) % 729] for b, r in bases)", "part1 = sum(eta ** r * D6[(98 * 2 ** r - b) % 729] for b, r in bases)"),
    ("Theorem 26.7: one acceptable ternary digit in three changed to one in two",
     "/ 3 * (1 + rec_sum(0, 0, k - 1, amax, eta, g))", "/ 2 * (1 + rec_sum(0, 0, k - 1, amax, eta, g))"),
    ("Theorem 26.7: the exponent 523 changed to 524 in the last inequality",
     "Fr(3, 2) ** (27 * 523) <", "Fr(3, 2) ** (27 * 524) <"),
    ("Theorem 26.7: m without the term sqrt q in the estimate of the size of q",
     "int(mp.floor((q - f - mp.sqrt(q)) / al)) * ls2", "int(mp.floor((q - f) / al)) * ls2"),
    ("Section 26.8: depth 75 changed to 74",
     "        if j + r < 75:\n", "        if j + r < 74:\n"),
    ("Section 26.8: at most 25 even inversions in place of 26",
     "if r < 26: stack.append((2 * y, j, r + 1))", "if r < 25: stack.append((2 * y, j, r + 1))"),
    ("Section 26.8: labels by odd count alone in the direct count of squares",
     "key = (j + r, j); C += 2 * lab.get(key, 0) + 1; lab[key] = lab.get(key, 0) + 1", "key = j; C += 2 * lab.get(key, 0) + 1; lab[key] = lab.get(key, 0) + 1"),
    ("Section 26.8: the pruning rule with one more step",
     "if (v + 1) * 2 ** r > (Z + 1) * 3 ** r: continue", "if (v + 1) * 2 ** r > (Z + 1) * 3 ** (r + 1): continue"),
    ("Section 26.8: inverse depth 60 in place of 72 (the deepest node of the search is at depth 61)",
     "if dep < 72: stack.extend((u, dep + 1) for u in preds(v))", "if dep < 60: stack.extend((u, dep + 1) for u in preds(v))"),
    ("Proposition 26.8: the entry 0.0002114 changed to 0.0002115",
     "Fr(2114, 10 ** 7)", "Fr(2115, 10 ** 7)"),
    ("Section 26.9: the factor 877/127 changed to 876/127",
     "qs - Fr(877, 127) * up", "qs - Fr(876, 127) * up"),
    ("Section 26.9: the entry 0.00000661 changed to 0.00000662",
     "Fr(661, 10 ** 8)", "Fr(662, 10 ** 8)"),
    ("Section 26.9: multiples of 16 in place of multiples of 8 in the first finite check",
     "(E8, (3, 24, 3), (33, 32), 8)", "(E8, (3, 24, 4), (33, 32), 8)"),
    ("Lemma 26.9: s_d = (4d - d^2)_+ / 2 in place of / 3",
     "sd = lambda d: Fr(max(4 * d - d * d, 0), 3)", "sd = lambda d: Fr(max(4 * d - d * d, 0), 2)"),
    ("Lemma 26.9: the move by one halving in place of two",
     "v1 = v + (1 << (e - 2))", "v1 = v + (1 << (e - 1))"),
]

if __name__ == "__main__":
    src = open(os.path.join(HERE, "sec26_check.py")).read()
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
