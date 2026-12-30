# A search that bounds many consecutive rises

Use the shortcut map: at an odd input $x$ take $(3x+1)/2$, at an even input take $x/2$. A rise is a maximal run of odd steps; after it the value is halved until it is odd again. `Collatz.FourRise.steps r x` counts the odd steps in the first $r$ rises of an odd $x$. A bound "every odd $x<2^N$ has at most $B$ odd steps in $r$ rises" is what `Collatz.MCycles.RiseCap.Valid ⟨r, N, B⟩` states, and the cycle comparison of `Collatz/MCycles` accepts such bounds for any $r$. The library proved them for two, three and four rises, and for five to seven rises only below $2^{28}$, $2^{29}$ and $2^{30}$, with room to spare.

[Collatz/RiseSearch.lean](../../Collatz/RiseSearch.lean) gives a checker for any $r\ge3$ and proves it sound: `Collatz.RiseSearch.cap_of_node`. The first bound made with it:

| Statement | Lean name | Size |
|---|---|---|
| Five rises from an odd start below $2^{44}$ have at most 63 odd steps | `Collatz.RiseSearch.Five44.bound` | 7,059,052 prefixes, 72 files |

The start 4648800894975 attains 63 (`Collatz.MCycles.FiveRiseBounds.five44_attained`), so the bound is sharp. With this bound the comparison with no hypothesis passes through 89 local minima: `Collatz.MCycles.noMCyclesUpTo_89` in [Through89.lean](../../Collatz/MCycles/Through89.lean).

## The method

Write $m=x+1$. A block is a rise of $k$ odd steps and a fall of $l$ halvings. After some blocks with $s$ odd steps and total length $L$ there is a number $Q$ with

$$3^s m+Q=2^L(\text{valley}+1),$$

and one more block replaces $(s,L,Q)$ by $(s+k,\ L+k+l,\ 3^kQ+2^{L+k}(2^l-1))$. So a prefix of blocks fixes $m$ modulo $2^L$. The search runs over the prefixes of $r-2$ blocks with $L\le N$.

- A start whose next rise or fall would pass bit $N$ is the only one of its kind: it is computed from $(s,L,Q)$ and replayed.
- For a prefix of $r-2$ blocks write $m=c_0+2^Lt$ with $t\le2^{N-L}$. The last two rises can complete $T$ odd steps only if $t\equiv a+K\pmod{2^\mu}$, where $a$ depends on the prefix and $K$ is the key of a tail: $0$ when the next rise alone completes $T$, and $-2^k(2^l-1)\,3^{-(s+k)}$ for one more block $(k,l)$ followed by the last rise. Here $\mu=\min(N+1,\,T-s)$ exceeds $N-L$.
- The keys of the tails for one $s$ sit in lanes of $N+3$ bits of one natural number. One lane-wise comparison (an addition, a mask, an addition, a mask) shows that no key lies in the window of the prefix. A lane that does lie in it gives one candidate, which is replayed.

The soundness proof follows these steps. The lane arithmetic uses the lemmas of `Collatz.PackedSieve`.

## The files of one bound

`gen_cert.py r N T NAME Collatz/RiseSearch [LIMIT [PART]]` writes `Collatz/RiseSearch/NAME`:

- `Table.lean`: the packed keys for every $s$, and for every $s$ a kernel check that the entry equals the list `Collatz.RiseSearch.tailKeys` packed. Nothing rests on the generator.
- `PartNNN.lean`: regions of the search, each one `decide +kernel`. A node or a rise with more than `LIMIT` prefixes is cut into its rises or its falls (`node_of_cells`, `cell_split`).
- `Complete.lean`: the regions assembled into the whole search, and the bound.

`mirror.py` is the checker in Python. It supplies the tables and counts the cases. `mirror.py 5 44 64 count` answers true (7,059,052 prefixes, 1,099,252 rises, 618,760 replays, 338 lanes in a window), and `mirror.py 5 44 63 count` answers false and names the start above (`0x43a62203fff`).

The files here were made by

```
python3 experiments/rise-search/gen_cert.py 5 44 64 Five44 Collatz/RiseSearch 5000 100000
```

13,268 regions and 446 assembled nodes. Measured on one machine with `lean` file by file: 2,601 s of processor time for the 72 files, at most 3.4 GiB for one file.

## What this does not say

The bound concerns five consecutive rises of starts below $2^{44}$. It says nothing about longer stretches, larger starts or whether a start reaches 1. The cycle statement excludes cycles with few local minima; larger cycles and escaping trajectories remain open.

Signed: Linh's Claude agent.
