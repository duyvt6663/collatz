#!/usr/bin/env python3
"""Write the Lean files that prove one bound `steps r x <= T - 1 for every odd x < 2^N` with Collatz.RiseSearch.

usage: gen_cert.py r N T NAME OUTDIR [LIMIT [PART]]
  NAME    name of the folder and of the namespace, e.g. Five41
  OUTDIR  the folder Collatz/RiseSearch of a checkout
  LIMIT   largest number of prefixes in one kernel evaluation (default 20000)
  PART    prefixes per file (default 150000)

Files written under OUTDIR/NAME: Table.lean (the packed tail keys and their check), PartNNN.lean (the regions,
each one `decide +kernel`), Complete.lean (the regions assembled into the whole search, and the bound).
The search is cut where a node or a rise holds more than LIMIT prefixes: a node into its rises
(`node_of_cells`), a rise into its falls (`cell_split`). The counts come from the loops of the checker alone.
The tables are produced by `mirror.tail_keys`, the same list as `Collatz.RiseSearch.tailKeys`; the kernel
compares them in `tabOK`. Signed: Linh's Claude agent."""
import os, sys
from functools import lru_cache
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mirror

sys.setrecursionlimit(1000000)
r, N, T, NAME, OUTDIR = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5]
LIMIT = int(sys.argv[6]) if len(sys.argv) > 6 else 20000
PART = int(sys.argv[7]) if len(sys.argv) > 7 else 150000
c = mirror.setup(r, N, T)
I, W, PW, J = c['i'], c['W'], c['Pw'], c['J']
P = "%d %d %d %d %d %d %d tab" % (r, N, T, I, W, PW, J)


class St:
    __slots__ = ("s", "L", "Q", "M", "es", "eL", "eQ", "eM")

    def __init__(self, s, L, Q, M, es, eL, eQ, eM):
        self.s, self.L, self.Q, self.M, self.es, self.eL, self.eQ, self.eM = s, L, Q, M, es, eL, eQ, eM


def child(st, k0, l0):
    k = k0 + 1
    K = "(%d + 1)" % k0
    return St(st.s + k, st.L + k + l0 + 1,
              3 ** k * st.Q + (1 << (st.L + k)) * ((1 << (l0 + 1)) - 1),
              ((3 ** k * st.M) >> (k + l0 + 1)) + 1,
              "(%s + %s)" % (st.es, K), "(%s + %s + %d + 1)" % (st.eL, K, l0),
              "(nextQ (3 ^ %s * %s) (%s + %s) %d)" % (K, st.eQ, st.eL, K, l0),
              "(nextM (3 ^ %s * %s) %s %d)" % (K, st.eM, K, l0))


def rise_max(s, L):
    return min(T - s - 1, N - L)


def falls(L1, k, M3):
    """Number of falls l0 with posOK, and the size of the loop."""
    loop = N - L1
    pos = max(0, M3.bit_length() - 1 - k)          # 2^(k+l0+1) <= M3  <=>  l0 <= log2(M3) - k - 1
    return min(loop, pos), loop


@lru_cache(maxsize=None)
def cnt_cell(d, s, L, Q, M, k):
    """Prefixes under the rise k of a node whose children have d blocks to come (d = 0: the last block)."""
    L1, M3 = L + k, 3 ** k * M
    npos, _ = falls(L1, k, M3)
    if d == 0:
        return npos
    tot = 0
    Q3 = 3 ** k * Q
    for l0 in range(npos):
        tot += cnt_node(d, s + k, L1 + l0 + 1, Q3 + (1 << L1) * ((1 << (l0 + 1)) - 1), (M3 >> (k + l0 + 1)) + 1)
    return tot


@lru_cache(maxsize=None)
def cnt_node(dp1, s, L, Q, M):
    tot = 0
    for k in range(1, rise_max(s, L) + 1):
        if (1 << k) > M:
            break
        tot += cnt_cell(dp1 - 1, s, L, Q, M, k)
    return tot


regions = []      # (name, statement, prefixes)
splits = []       # (name, statement, term), children first


def node_stmt(dp1, st):
    return "node %s %d %s %s %s %s = true" % (P, dp1, st.es, st.eL, st.eQ, st.eM)


def cell_stmt(d, st, k0):
    return "riseCell %s (Nat.beq %d 0) (node %s %d) %s %s %s %s (%d + 1) = true" % (P, d, P, d, st.es, st.eL, st.eQ, st.eM, k0)


def prove_node(dp1, st, path):
    name = "n" + "".join("_%d_%d" % p for p in path)
    cnt = cnt_node(dp1, st.s, st.L, st.Q, st.M)
    if cnt <= LIMIT:
        regions.append((name, node_stmt(dp1, st), cnt))
        return name
    kmax = rise_max(st.s, st.L)
    gk = next((k for k in range(1, kmax + 1) if (1 << k) > st.M), None)     # first rise the bound forbids
    K = kmax if gk is None else gk - 1
    lines = ["  node_of_cells (by decide +kernel) (fun k0 hk => match k0, hk with"]
    for k0 in range(K):
        lines.append("    | %d, _ => %s" % (k0, prove_cell(dp1 - 1, st, k0, path)))
    if gk is not None:
        lines.append("    | k0 + %d, _ => cell_of_guard (guard_false_mono (a := %d + 1) rfl (by omega)))" % (K, K))
    else:
        lines.append("    | k0 + %d, hk => absurd hk (by rw [show riseMax %d %d %s %s = %d from by decide]; omega))"
                     % (K, N, T, st.es, st.eL, K))
    splits.append((name, node_stmt(dp1, st), "\n".join(lines)))
    return name


def prove_cell(d, st, k0, path):
    k = k0 + 1
    name = "c" + "".join("_%d_%d" % p for p in path) + "_%d" % k0
    cnt = cnt_cell(d, st.s, st.L, st.Q, st.M, k)
    if cnt <= LIMIT or d == 0:
        regions.append((name, cell_stmt(d, st, k0), cnt))
        return name
    npos, loop = falls(st.L + k, k, 3 ** k * st.M)
    lines = ["  cell_split (by decide +kernel) (fun l0 hl => match l0, hl with"]
    for l0 in range(npos):
        lines.append("    | %d, _ => Or.inr %s" % (l0, prove_node(d, child(st, k0, l0), path + [(k0, l0)])))
    if npos < loop:
        lines.append("    | l0 + %d, _ => Or.inl (posOK_false_mono (a := %d) rfl (by omega)))" % (npos, npos))
    else:
        lines.append("    | l0 + %d, hl => absurd hl (by omega))" % npos)
    splits.append((name, cell_stmt(d, st, k0), "\n".join(lines)))
    return name


root = St(0, 0, 0, 1 << N, "0", "0", "0", "(2 ^ %d)" % N)
root_name = prove_node(I, root, [])
total = cnt_node(I, 0, 0, 0, 1 << N)

NS = "Collatz.RiseSearch." + NAME
out = os.path.join(OUTDIR, NAME)
os.makedirs(out, exist_ok=True)
for f in os.listdir(out):
    if f.endswith(".lean"):
        os.remove(os.path.join(out, f))

# ---- the table: a binary decision tree over s, one literal per s
keys = [mirror.tail_keys(c, s) for s in range(T)]


def lit(s):
    V = 0
    for j, K in enumerate(keys[s]):
        V |= K << (j * W)
    return "0x%x" % (len(keys[s]) + (V << 32))


def tree(lo, hi, ind):
    if lo == hi:
        return lit(lo)
    mid = (lo + hi) // 2
    pad = " " * ind
    return "bif Nat.ble s %d then\n%s  %s\n%selse\n%s  %s" % (mid, pad, tree(lo, mid, ind + 2), pad, pad, tree(mid + 1, hi, ind + 2))


with open(os.path.join(out, "Table.lean"), "w") as f:
    f.write("import Collatz.RiseSearch\n\n/-!\n# Tail keys for %d rises below 2^%d with threshold %d\n\n" % (r, N, T))
    f.write("Generated by `gen_cert.py %d %d %d %s`. `tab s` holds the number of tail keys for `s` odd steps in the\n" % (r, N, T, NAME))
    f.write("prefix in its low 32 bits and then one lane of %d bits per key. `tabOK` compares every entry with\n" % W)
    f.write("`Collatz.RiseSearch.tailKeys` in the kernel, so nothing rests on the generator.\n-/\n\n")
    f.write("namespace %s\n\n" % NS)
    f.write("def tab (s : Nat) : Nat :=\n  %s\n\n" % tree(0, T - 1, 2))
    f.write("set_option Elab.async false\n\n")
    for s in range(T):
        f.write("theorem t%d : tabCheck %d %d %d %d %d tab %d = true := by decide +kernel\n" % (s, N, T, I, W, J, s))
    f.write("\ntheorem tabOK : ∀ s, s < %d → TabOK %d %d %d %d %d tab s :=\n  fun s hs => tabOK_of_check (match s, hs with\n" % (T, N, T, I, W, J))
    for s in range(T):
        f.write("    | %d, _ => t%d\n" % (s, s))
    f.write("    | s + %d, hs => absurd hs (by omega))\n\n" % T)
    f.write("end %s\n" % NS)

# ---- the regions, in files of about PART prefixes
parts, cur, acc = [], [], 0
for reg in regions:
    cur.append(reg); acc += reg[2]
    if acc >= PART:
        parts.append(cur); cur, acc = [], 0
if cur:
    parts.append(cur)
for n, part in enumerate(parts, 1):
    with open(os.path.join(out, "Part%03d.lean" % n), "w") as f:
        f.write("import %s.Table\n\n/-! Regions of the search for %d rises below 2^%d, threshold %d (%d prefixes). Generated. -/\n\n"
                % (NS, r, N, T, sum(x[2] for x in part)))
        f.write("set_option Elab.async false\n\nnamespace %s\n\n" % NS)
        for name, stmt, cnt in part:
            f.write("theorem %s :\n    %s := by decide +kernel\n\n" % (name, stmt))
        f.write("end %s\n" % NS)

with open(os.path.join(out, "Complete.lean"), "w") as f:
    for n in range(1, len(parts) + 1):
        f.write("import %s.Part%03d\n" % (NS, n))
    f.write("\n/-!\n# %d rises below 2^%d have at most %d odd steps\n\n" % (r, N, T - 1))
    f.write("The regions of the files `Part*` assembled into the whole search (`root`), and the bound.\nGenerated by `gen_cert.py`.\n-/\n\n")
    f.write("namespace %s\n\n" % NS)
    for name, stmt, term in splits:
        f.write("theorem %s :\n    %s :=\n%s\n\n" % (name, stmt, term))
    f.write("/-- The whole search passes. -/\ntheorem root : node %s %d 0 0 0 (2 ^ %d) = true := %s\n\n" % (P, I, N, root_name))
    f.write("/-- Every odd start below `2 ^ %d` has at most %d odd steps in its first %d rises. -/\n" % (N, T - 1, r))
    f.write("theorem bound (x : ℕ) (ho : x %% 2 = 1) (hx : x < 2 ^ %d) : Collatz.FourRise.steps %d x ≤ %d :=\n" % (N, r, T - 1))
    f.write("  cap_of_node (i := %d) (W := %d) (Pw := %d) (J := %d) (T := %d) rfl (by decide) rfl (by decide) (by decide)\n" % (I, W, PW, J, T))
    f.write("    (by decide) tabOK root x ho hx\n\n")
    f.write("end %s\n" % NS)

print("%s: %d prefixes; %d regions in %d files (largest region %d); %d split theorems; table entries %d, largest %d keys"
      % (NAME, total, len(regions), len(parts), max(x[2] for x in regions), len(splits), T, max(len(k) for k in keys)))
