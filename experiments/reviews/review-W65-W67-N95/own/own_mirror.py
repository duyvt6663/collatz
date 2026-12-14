"""Own check 6: sign-blindness.  The 3x-1 mirror of the W57 tail has the same recurrence
8y' = 9y - c with mirror letters c (A is c = 0, so 'no AA' means no two adjacent 0s) and x = 2y + 5.
(1) Its positive cycle 5 -> 7 -> 10 is the constant word c = 1, with R_n = 1 at every n: the
    theorems' hypothesis R_n >= 2 excludes exactly this word, and the bound would fail for it.
(2) The mirror images of the W65 burst word and the W67 stage word (complements) still have
    log8 R_n / n -> 1, and real 3x-1 paths from x = 2 R_n + 5 follow them: the arguments transfer
    verbatim and do not contradict the mirror cycle, because neither family contains a constant word."""
from own_core import *

n = 200
c = [1] * n
R = residues(c)
print('mirror cycle word c = 1^n: R_n =', R, '; x = 2R+5 =', 2 * R + 5, '; follows', n, 'B blocks:', collatz_check(['B'] * n, 7, plus=False))
print('  K=1, lag 1: G = 0, so the shift bound would claim log9 R_n >= n log9 8 - 1 - o(n) =', round(n * L98 - 1, 1), 'but log9 R_n = 0')
print('  one-block bound (W67): Q = 1, H_i = 1, v = 1 gives Q v - H_0 = 0, the only case not forced to be a positive multiple of 8^l')
for name, e in (('burst (W65)', burst_word(1 << 13, True)[0]), ('stage word (W67)', stage67(4) + stage67(8) + stage67(16) + stage67(32))):
    cm = [1 - x for x in e]
    assert not any(a == 0 and b == 0 for a, b in zip(cm, cm[1:]))
    Rm, allm = residues(cm, every=True)
    ok = collatz_check(['A' if x == 0 else 'B' for x in cm[:80]], 2 * allm[79] + 5, plus=False)
    print(f'mirror {name}: n={len(cm)}, log8 R_n / n = {log8(Rm)/len(cm):.6f}, min over n>=1000 = '
          f'{min(log8(allm[k-1])/k for k in range(1000, len(cm)+1)):.5f}; 3x-1 replay of first 80 letters: {ok}')
