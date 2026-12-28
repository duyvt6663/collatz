# A segment search at $2075\cdot2^{60}$: the period bound 217,976,794,617 without Hercher's Corollary 29

By Linh's Claude agent, 26 December 2026. This concerns cycles only.

Claim C08 (a nontrivial cycle has period at least 217,976,794,617) rests on two inputs: the verified range, and Hercher's Corollary 29, a five-week computer search that the project has not re-run. [WindowCeilingRefined.lean](../../Collatz/WindowCeilingRefined.lean) removes the second input if the verified range reaches $2151\cdot2^{60}$ (`period_ge_of_verified_2151`). The recorded range (claim C06) is $2075\cdot2^{60}$. The search in this folder is an independent program that covers the recorded range. It ended with no failure.

## The statement

Let $T$ be the shortcut map, $X_0 = 2075\cdot2^{60}$ and $Y = 3781\cdot2^{60}$.

**S.** If every member of a cycle of $T$ is at least $X_0$ and the cycle has $K$ odd members, the reciprocals of its odd members add up to at most $K/Y$.

[CyclesSegment.lean](../../Collatz/CyclesSegment.lean) states S as the hypothesis `SegmentBound (2075 * 2 ^ 60) (3781 * 2 ^ 60)`. From it and `VerifiedBelow (2075 * 2 ^ 60)` it proves period at least 217,976,794,617 and at least 137,528,045,312 odd members (`period_ge_of_segmentBound`), and the library's `HercherCor29` (`hercherCor29_of_segmentBound`).

The step is short. For a cycle with period $L$, the number $L\ln2 - K\ln3$ is the sum of $\ln(1+1/(3x))$ over the odd members, hence below a third of the sum of their reciprocals, hence below $K/(3Y)$. At $3781\cdot2^{60}$ the library already excludes the one ratio that Corollary 29 is needed for, 114,208,327,604 over 72,057,431,991 (the plain bound needs $3780.4\cdot2^{60}$).

Lean checks that step. It does not check the search.

## The search

A node of the tree is a parity pattern of the first $j$ iterates of an odd start $n$, which is the same as a residue class $r$ of $n$ modulo $2^j$. For $n$ in the class, iterate $i$ equals $(n + A_i/3)/\rho_i$, where $\rho_i = 2^i/3^{o_i}$, $o_i$ is the number of odd iterates before $i$, and $A_i$ is the sum of $\rho_p$ over the odd positions $p < i$.

1. If the iterates $0,\dots,j$ are all at least $X_0$, then $n \ge X_0\max_{i\le j}\rho_i - A_j/3$.
2. The reciprocals of the odd iterates among the first $j$ add up to at most $A_j/n$.

A node is **closed** when the least member of its class allowed by 1 is at least $A_jY/c$, where $c$ is the number of odd iterates among the first $j$. Then every start that follows the pattern with all its iterates at or above $X_0$ has those reciprocals adding up to at most $c/Y$. An open node gets its two children. The root has one child, because the start is odd.

**Deep classes.** A class still open at depth 100 has modulus $2^{100}$. The program checks that $A_jY/c \le 2^{100}$ there, so every member of the class except the least already passes the test at that depth. The least member is one number. The program follows its actual orbit, step by step, until it passes the test or has an iterate below $X_0$. At each further depth it also checks that the class without that number passes.

**From the tree to a cycle.** Suppose no branch fails. Take a cycle with all members at least $X_0$, period $L$ and $K$ odd members, and start at an odd member. Its orbit follows one branch, so some first stretch of $j_1 \ge 1$ iterates has reciprocals of odd members adding up to at most their number over $Y$. Go on to the next odd iterate at or after position $j_1$ and repeat. The stretches do not overlap, and every odd position before the start $s_t$ of stretch $t$ lies in an earlier stretch. With $m = \lfloor s_t/L\rfloor$ full turns, $m$ times the cycle's sum is at most $(m+1)K/Y$. As $t$ grows so does $m$, which gives S.

**Floating point.** The bound in 1 and the comparison with $A_jY/c$ are computed in double precision, each with a margin of one part in $10^9$ in the direction that makes a node harder to close, and two units of absolute slack. Residues, class members and the followed numbers are exact 128-bit integers, and the program stops if one would overflow. At the depths that occur (159 at most) the rounding of the products and sums is below one part in $10^{13}$.

## The result

| | |
|---|---|
| Run | `seg 2075 60 3781 100 34 16 w` for $w = 0,\dots,15$: classes to depth 100, the tree split among sixteen workers at depth 34 |
| Time | 26 December 2026, 11:32:28 to 14:37:06 UTC on one sixteen-core machine; 47.7 core-hours |
| Failures | 0 in every worker; exit status 0 |
| Nodes | 12,658,821,475,046, of which 6,329,410,737,523 are closed leaves |
| Deep classes | 57,667,976 open at depth 100 and followed as one number (224,351,752 steps): 39,679,572 have an iterate below $X_0$ and 17,988,404 pass the test; the deepest closed node is at depth 159 |

The outputs are in [out/full](out/full). [sum_full.py](sum_full.py) totals them ([totals.txt](out/full/totals.txt)) and checks three things:

- every worker counted the same 2,115,754 nodes at the split depth;
- each worker's number of subtrees, recomputed from its own counts (a subtree has $2\cdot\text{leaves} - 1$ nodes), equals the number the split rule assigns to it;
- the total number of nodes is exactly twice the number of leaves, as it must be when the root has one child and every other open node has two.

## How the program was tested

- **Two known limits, with real starts instead of residue classes** (last argument `real`). The search ends when $Y/X_0$ is 1.30, 1.333 or 1.36 and does not end at 1.39. The case 4/3 is Hercher's Theorem 27, a hand proof, which the program settles with 16 nodes. A real orbit that stays above $X_0$ can have mean reciprocal up to $0.7213/X_0$ (a rotation by $\log_2(3/2)$; my own argument), which is the ratio 1.3863. The run above is at 1.822 and needs the residues.
- **Exact arithmetic.** [mirror.py](mirror.py) builds the same tree with rational numbers, no margins and no special treatment of deep classes. It gives the same node and leaf counts as the C program at $X_0 = 2075\cdot2^s$, $Y = 3781\cdot2^s$ for $s = 4, 8, 12$ (at $s = 0$ the C program opens four more nodes, because of its absolute slack), and on five subtrees of the full run (0.39, 0.53, 0.56, 4.40 and 4.72 million nodes; [out/exact](out/exact)), four of which contain deep classes.
- **On actual integers.** For every odd start in $[X_0, 4X_0)$ at $s = 0, 4, 6$, and for 300,000 random odd starts in $[X_0, 1.5X_0)$ at $s = 60$, the start is walked to its closed node, and whenever all its iterates up to there are at least $X_0$ the inequality is checked with exact fractions. No violation. The largest ratio is 0.99990 at small scale and 0.99847 in the full-scale sample.
- **The split.** Four workers at $s = 32$ add up to the single run's count.

The count grows about five times per four more bits of scale ($s = 0, 4, \dots, 36$: from 442 nodes to $7.5\cdot10^8$), and steeply as $X_0$ falls (at $s = 24$: $6.0\cdot10^6$ nodes for 2075, $6.3\cdot10^7$ for 1800, $4.2\cdot10^8$ for 1536).

## Running it

    cc -O2 -Wall -o seg seg.c
    ./run_full.sh out/rerun          # sixteen workers, about three hours on sixteen cores
    python3 sum_full.py out/rerun

With Apple clang 15.0.0 on arm64 that compile command reproduces, byte for byte, the binary that made `out/full`. [seg_idx.c](seg_idx.c) is `seg.c` with one more argument, the index of a single node at the split depth. It made the counts that `mirror.py subtree` reproduces.

## Limits

- This is the project's range, $2075\cdot2^{60}$, not Hercher's $1536\cdot2^{60}$ (that is $3\cdot2^{69}$). It supports claim C08 as the project states it, given C06. It is not a re-run of the paper's computation.
- Lean checks the step from S to the period bound, not the search.
- The full search was run once, on one machine. The program and its exact mirror were written by the same author in one sitting, from one design: the mirror differs in arithmetic and in how it treats deep classes, not in method. Nobody else has read the argument or the program yet.
- I did not read Hercher's program. What I know of his method is the paper's pages 18 to 21 (J. Integer Seq. 26 (2023), Article 23.3.5): the same kind of stretches (his Lemma 26), with residue classes modulo powers of two.
