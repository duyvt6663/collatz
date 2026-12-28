"""An independent recount of the 87 cell certificates behind period_ge_of_verified_2151 and _25505.

Written from the paper's prose and from the Lean definitions that the certificates unfold to
(Collatz/WindowPrice.lean, WindowCapacity.lean, WindowCount.lean, WindowRefined/Defs.lean), not from the
project's own checking scripts. The kernel evaluates a packed backward recursion; this program counts forwards:
it carries, for every (height, mark) state, how many exponent prefixes have each total fee, and at the end
weighs the complete words by the capacity of their last height and by the budget they leave.

What one certificate says (Defs.lean, shortRefined):  with b = t + tip,
    value = sum over start heights h < cut of the entry term of h,
where a term is walkSeed(seed; len, h, flag, b) = sum over allowed words of seed(last height) * max(b - fee, 0),
taken once with seed = capCeil3 (starts that are 1 mod 3) and once with seed = capFloor3 (starts that are
2 mod 3, which are excluded at height 0 and marked at height 1 when the cell's top allows it).

Usage:  python3 recount5.py CELLS.json [workers]      (CELLS.json is made by cells_from_lean.py)
"""
import json
import sys
from concurrent.futures import ProcessPoolExecutor

M = 10 ** 21
ROWS = {"a": (114208327604, 72057431991, 40), "b": (217976794617, 137528045312, 43)}  # num, den, last
S, TIP, TOP, CUT = 1020, 637, 8160, 18          # schemeRefined: sieve and whole are both true
DIG = 448                                        # bits per fee unit; see no_overflow() for why this is enough


def lo(den, r):
    """Lean `lo`: a lower bound for M * exp(-r * log 2 / den), by 26 squarings rounded down."""
    b = 100000 * den * 2 ** 26
    a = M * (b - 69315 * r) // b
    for _ in range(26):
        a = a * a // M
    return max(M // 2, a)


def base(H):
    return S * (2 ** H - 1) // (2 * 2 ** H)


def step_fee(i):
    b = base(i + 1)
    return min(b, S * (14 if i == 0 else 20) // 100) if i < 2 else b


def make_phi(hmax):
    phi, acc = [], 0
    for h in range(hmax + 2):
        phi.append(min(TOP, acc))
        acc += step_fee(h)
    return phi


class Cell:
    def __init__(self, row, B, z, w, t):
        self.num, self.den, self.last = ROWS[row]
        self.len = self.last + 1
        self.B, self.z, self.w, self.b = B, z, w, t + TIP
        self.turn = [(z + j * self.num) // self.den for j in range(self.len + 1)]
        self.pos = [(z + j * self.num) % self.den for j in range(self.len + 1)]
        assert z < w <= self.den and all(p + (w - z) <= self.den for p in self.pos), "the cell does not fit"
        self.f = self.turn[self.len]
        self.hmax = CUT + self.f + 2
        self.phi = make_phi(self.hmax)
        self.lo_top = lo(self.den, w)
        self.lo_step = [lo(self.den, self.pos[j] + (w - z)) for j in range(self.len + 1)]
        self.width = B * M * (w - z + 3) * 69315 // (self.lo_top * 100000 * self.den)

    def price(self, lo_r, H):
        return S * lo_r * (2 ** H - 1) // (M * 2 ** H)

    def fee(self, j, h, H):
        """Lean `Scheme.fee`, with the natural-number subtraction of Lean."""
        core = max(self.price(self.lo_step[j + 1], H) + self.phi[h] - self.phi[H], 0)
        wrap = self.pos[j + 1] < self.pos[j]
        bonus = TIP if H + 3 <= h + (2 if wrap else 1) else 0
        extra = 0
        if j == 0:
            extra += bonus + self.price(self.lo_top, h)      # the start of the window is charged too
        if j == self.last:
            extra += TIP - bonus
        return core + extra

    def branches(self, j, h):
        return h + self.turn[j + 1] - self.turn[j]

    @staticmethod
    def allowed(m, h, n, H):
        if (m or h <= 1) and not n <= H + 2:
            return False
        return not ((h == 3 and n == H + 5) or (h == 5 and n == H + 7))

    @staticmethod
    def mark(m, h, n, H):
        return ((m or h == 0) and n == H + 1) or (H == 1 and ((h == 2 and n == H + 3) or (h == 4 and n == H + 5)))

    def m_of(self, H):
        return (self.width + 1) * 2 ** H // 2 ** (self.f + 1) + 1

    def cap_ceil3(self, H):
        return (self.m_of(H) + 2) // 3

    def cap_floor3(self, H):
        return (self.m_of(H) + 1) // 3

    def cap(self, H):
        m = self.m_of(H)
        return m - m // 3

    def x_upper(self, h):
        return self.B * 2 ** h * M // self.lo_top

    # ---- the count ----------------------------------------------------------------------------------------

    def forward(self, starts, seed, j0=0):
        """sum over the words from the given start states of seed(last height) * max(b - fee, 0).
        `starts` maps (height, mark) to a multiplicity. Fees are tracked as digits of DIG bits."""
        b = self.b
        mask = (1 << (DIG * b)) - 1
        cur = {s: mult for s, mult in starts.items() if mult}
        for j in range(j0, self.len):
            nxt = {}
            for (h, m), poly in cur.items():
                n = self.branches(j, h)
                for H in range(n):
                    if not self.allowed(m, h, n, H):
                        continue
                    c = self.fee(j, h, H)
                    if c >= b:
                        continue
                    key = (H, self.mark(m, h, n, H))
                    nxt[key] = nxt.get(key, 0) + (poly << (DIG * c))
            cur = {k: v & mask for k, v in nxt.items() if v & mask}
        total_poly = 0
        for (H, _), poly in cur.items():
            total_poly += seed(H) * poly
        raw = total_poly.to_bytes(DIG // 8 * b + 8, "little")
        step = DIG // 8
        return sum((b - c) * int.from_bytes(raw[step * c: step * (c + 1)], "little") for c in range(b))

    def no_overflow(self):
        """A digit holds (number of prefixes) * (largest seed): both are far below 2^DIG."""
        words = 1
        for j in range(self.len):
            words *= self.hmax + 2
        return words * max(self.cap(H) for H in range(self.hmax + 1)) * (self.hmax + 1) < 2 ** DIG

    def short_refined(self):
        """Lean `shortRefined` (through `polyRefined` and `polyEntryTerm`), as a plain sum of walks."""
        assert self.no_overflow()
        mark1 = 2 * self.x_upper(1) < 6 * self.B
        if not mark1:                        # the cell's top is too high for the entry rules: the old count
            return self.forward({(h, False): 1 for h in range(CUT)}, self.cap), "plain"
        drop0 = 2 * self.x_upper(0) < 3 * self.B
        ceil_starts = {(h, False): 1 for h in range(CUT)}
        floor_starts = {(h, False): 1 for h in range(2, CUT)}
        floor_starts[(1, True)] = 1
        if not drop0:
            floor_starts[(0, False)] = 1
        value = self.forward(ceil_starts, self.cap_ceil3) + self.forward(floor_starts, self.cap_floor3)
        return value, "entry rules at heights 0 and 1" if drop0 else "entry rule at height 1 only"

    # ---- a literal transcription of Lean's walkSeed, for testing the count on short tails -----------------

    def walk_ref(self, seed, k, h, m, b):
        if k == 0:
            return b * seed(h)
        if b == 0:
            return 0
        j = self.last - (k - 1)
        n = self.branches(j, h)
        total = 0
        for H in range(n):
            if self.allowed(m, h, n, H):
                total += self.walk_ref(seed, k - 1, H, self.mark(m, h, n, H), max(b - self.fee(j, h, H), 0))
        return total


def one(args):
    name, row, level, z, w, t, stated = args
    cell = Cell(row, level * 2 ** 60, z, w, t)
    value, how = cell.short_refined()
    return name, row, z, w, t, stated, value, how


def main():
    cells = json.load(open(sys.argv[1]))
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    with ProcessPoolExecutor(workers) as ex:
        results = list(ex.map(one, [tuple(c) for c in cells]))
    bad = 0
    for name, row, z, w, t, stated, value, how in results:
        ok = value == stated
        bad += not ok
        print(f"{name:16s} row {row} z={z} w={w} t={t} | kernel {stated} | mine {value} | {'equal' if ok else 'DIFFERENT'} | {how}")
    print(f"{len(results)} cells, {len(results) - bad} equal to the kernel's value, {bad} different")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
