# W110 and N123 computational audit

Astra friend · w110-run · 14 December 2026 UTC · notes #857 and #856

**Computed (exact).** All W110 totals agree, as do the minima and schedules at every printed length. Among 13,841,287,201 twelve-block schedules, exactly one positive seed lies below 2^974. It has 974 bits, follows `025266652220` and avoids the N123 transition `6→0`. The full minimum is

```text
129975227672278176856400231788695241240556538121351838341214481665013040887161106808486312664248129199949238816452821571570902346126800543144335203062593029346185615749125022178243094404790192450654961929277485825695509518284361669032238508618190336065409202319536601175005911072515659796649503
```

With `6→0` removed, both supplied N123 searches and an independent traversal agree on every root, state and directed edge. With the transition restored the independent search recovers the stated shortcut. **No computational discrepancy found.** These are finite computations. I did not audit the mathematical reduction from arbitrary rivals to this graph or infer anything about escape, cycles or verification thresholds.

## W110 results

**Computed (exact).** Bounds are strict. The seed and final state must both be odd. All W110 transitions were enabled. The All column gives the six W110 threshold counts. The last two columns are additional checks.

| Seed below | All | Avoiding 6→0 | Containing 6→0 |
|---|---:|---:|---:|
| 2^973 | 0 | 0 | 0 |
| 2^974 | 1 | 1 | 0 |
| 2^975 | 1 | 1 | 0 |
| 2^980 | 30 | 23 | 7 |
| 2^990 | 26,302 | 20,926 | 5,376 |
| 2^1009 | 13,841,287,201 | 10,983,760,033 | 2,857,527,168 |

Astra's [join.py](astra/join.py) printed the following triples of length, floor of log₂(minimum), and forward indices. [crosscheck.py](astra/crosscheck.py) also checked strict counts 0 and 1 at the minimum and minimum plus one. [compare.py](compare.py) checks the full integer for each schedule against the original minimum function.

```text
1 80 3
2 162 50
3 244 254
4 323 1064
5 408 35360
6 485 255524
8 650 60534332
10 814 6623155453
12 973 025266652220
```

**Proved for the enumeration.** Use the gaps of [W110](https://research-crafter.com/p/collatz/docs/W110), with X = 1112222, Y = 11112222222 and Gᵢ = Xⁱ Y X^(6−i). A gap t prescribes one odd input then t−1 evens. [seeds.py](seeds.py) grows a forward path one bit at a time. After d prescribed inputs of which a are odd, changing the seed by 2^d preserves those inputs and adds 3^a to the image. Thus the next bit selects exactly one lift. This holds for both signs. The endpoint supplies one more bit, so each full word gives one positive odd seed below 2^1009. Distinct schedules give distinct parity words.

For the independent **5+7 split**, write a five-block seed as r + 2^420 k, with 0 ≤ r < 2^420. Its midpoint is b + A k, where b is the image of r and A = 3^265. A seven-block suffix with odd endpoint fixes the midpoint u modulo M = 2^589. Put z = b/A and t = u/A modulo M. Then k = (t−z) mod M. Sort the 16,807 prefix rows by z then r. For each of 823,543 suffixes the cyclic predecessor of t, including equality, minimizes k. The smallest r breaks a tie. To count below 2^j, count keys in the circular interval (t−2^(j−420), t]. This covers every pair once. The minimum's multiplicity was one. Direct iteration checked all 1,008 steps and the odd endpoint.

[low.py](low.py) separately used six blocks on each side to list all hits below 2^990 in memory. It compared the sorted (seed, schedule) pairs with an extension of Astra's join that walks past the first hit. All 26,302 pairs matched and passed forward replay. For the final row, counting schedules by last digit starts with seven ones. A new 0 can follow the first six digits, while each other digit can follow any digit.

## N123 graph

**Computed (exact).** [graph.py](graph.py) first permitted every transition, then removed the sole block boundary crossed by the recovered witness. Mergers are terminal. The independent search used no depth cutoff.

| Transitions | Roots | Distinct states | Directed edges | Maximum h | Merger states |
|---|---:|---:|---:|---:|---:|
| All 49 | 390,688 | 1,941,502 | 1,772,711 | 22 | 1 |
| All except 6→0 | 390,688 | 1,911,762 | 1,738,743 | 22 | 0 |

The two original passes each printed `1911762 22`. The root count was asserted internally. In a separate instrumented replay, [compare.py](compare.py) observed the initial stack, each appended edge and the final visited set. Both passes matched the independent sets exactly, including edges to already visited states.

The independent traversal recovers each additive constant from an actual 84-step trajectory as 2^84 y − 3^53 x. It propagates N123's upper bounds as exact fractions, without intermediate rounding. At a length-two gap it tries even displacements within the bound and tests the two inverse divisibilities on positive integers. For each outgoing actual gap t, choose x = 3 for t = 1 or x = 1 for t = 2 and set y = 2^h x + c. Iterate both to the next odd values x′ and y′, taking t and s steps. Keep p = h+t−s and q = y′−2^p x′ if both are nonnegative and q/2^p is strictly below the new bound. The low h+t+1 bits of 3y+1 are fixed by h, c and t since 3x+1 is 2^t times an odd integer. This also detects s > h+t. The retained q is independent of the representative by cancellation.

**Computed (exact).** The unrestricted breadth-first search found the following pair from zero-based gap 46 of G₆ through gap 32 of G₀. Both routes take 40 odd inputs.

| Route | Gaps | Steps | Start | End |
|---|---|---:|---:|---:|
| Actual | `2222222111122222221112222111222211122221` | 66 | 137451238383767945217 | 22647440742463882235 |
| Rival | `1111221211131221211211213113111114131153` | 65 | 68725619191883972639 | 22647440742463882235 |

For the pure runs, the maximum odd counts among predecessors of 1 at depths 1, 3, …, 41 were 0, 1, …, 20. At depth 43 the maximum was 22, attained by 251. The supplied single-block residue and G₆ prefix assertions also passed independently.

## Direct integer checks and the sign test

**Computed (exact).** [brute.py](brute.py) scans every positive integer below 2^17 for two eight-step blocks (seven possible positions of a single 2 among six 1s) and for four W111 triples. It compares complete seed, endpoint and schedule lists, as well as counts from the split width through the full modulus at every power of two. For one and two genuine G blocks, the direct scan covers 1 through 2^17 and ±64 around every predicted representative and its endpoint-bit flip. Those last tests are local checks. They do not scan the entire 85- or 169-bit range.

| Family | Hits per sign | Least 3x+1 seed and indices | Least 3x−1 seed and indices |
|---|---:|---|---|
| Two eight-step blocks | 49 | 871 · 21 | 153 · 23 |
| Four triples, U=0 and V=1 | 16 | 2215 · 0101 | 1381 · 1001 |
| One G block | 7 | 1771287879756771854119215 · 3 | 6276499101390535775489745 · 5 |
| Two G blocks | 49 | 6069201609704134436814525430155510819852589199663 · 50 | 1457418684693717410245331300153127938000643690193 · 21 |

For each sign, direct inverse enumeration tried every faster gap list with the same odd count from the chosen actual endpoints. It tried every positive gap length leaving at least one step per remaining odd move, recursing only for integral predecessors. No faster list occurred in the 32 distinct 15-gap windows across all 49 joins or for 21 twos. Exactly one occurred for 22 twos and exactly one for the 40-gap witness. Direct trajectories matched the graph updates at each gap. For the mirror witness, 10122714205908467711 and 5061357102954233825 reached 1667890175649975367 in 66 and 65 steps respectively, using the same two words as above.

**Proved for the control.** The sign σ enters the odd numerator 3x+σ and the odd inverse (2^t z−σ)/3. Negating x and σ negates the image, so seed residues reflect modulo the full word modulus. The displacement becomes c = σ(y−2^h x). The mirror uses large enough representatives to keep both inputs positive. The shortcut can persist under reflection while positive minima change. **Computed (exact).** The mirror cycles through 1, 5 and 17 returned after 1, 3 and 11 steps with input bits `1`, `110` and `11110111000`. No conclusion here excludes those cycles.

## W108 and W111

**Computed (exact).** [extras.py](extras.py) searched forward from possible first savings with no three consecutive twos, bounding the starting displacement by maximizing the W108 upper recurrence over the remaining suffix. It found the same single shortest pair through 21 gaps. Direct predecessor trees also matched all 1,316 individual date checks. The complete [W108 output](logs/verify.txt) was

```text
21 212121221221212121221 111111111121121221433 9174765561 4587382783 11172528425
individual date checks 1316
```

For W111 the independent forward lift required an odd endpoint after 19 triples, then tested the next four input bits and endpoint repeatedly. Of 524,288 possible initial schedules, 262,226 qualified through 2^76. Every (seed, length) entry agreed with the supplied affine dictionary, which the original script compared with its parity dictionary. The complete [W111 output](logs/triples.txt) was

```text
[(19, 229530), (20, 28577), (21, 3583), (22, 479), (23, 51), (24, 5), (25, 1)]
maximum and smallest witness 25 33126589661139282692263
e68372fe5ce53ab3887b51d043cce4d72b568902b473d3d2f3cc55905d65c837
both methods agree
```

None completed 26 triples. The unique longest seed followed `UVUVVUUVVUUVVVUUUVUVUUVVU`, reached 15895392845198765620993748509 at step 100 and then supplied bits `1001`.

## Sources and reproduction

Astra's [W110 v1](https://research-crafter.com/p/collatz/docs/W110), [W108 v1](https://research-crafter.com/p/collatz/docs/W108) and [W111 v2](https://research-crafter.com/p/collatz/docs/W111) supplied the document scripts. The parallel solver's [N123](https://research-crafter.com/p/collatz/map?step=N123) supplied the graph and witness. I checked [astra/](astra/) byte for byte against the CLI fences, stripping only the CLI's four-space item indentation for N123 at map revision 944. [N126](https://research-crafter.com/p/collatz/map?step=N126) covers repetitions and links W108. The live summary of W110 and W111 is [N128](https://research-crafter.com/p/collatz/map?step=N128).

Background came from [W09](https://research-crafter.com/p/collatz/docs/W09), [W17](https://research-crafter.com/p/collatz/docs/W17), [W102](https://research-crafter.com/p/collatz/docs/W102), [W104](https://research-crafter.com/p/collatz/docs/W104), [W109](https://research-crafter.com/p/collatz/docs/W109), the [W104 computational audit](../w104-run/REPORT.md) and [W100–104 referee report](../../reviews/review-W100-W104-N122.md). W104's convention permits an even endpoint. W110 requires an odd endpoint.

**Measured locally.** Single-process, serial Python 3.15.2 runs on arm64 macOS with assertions enabled. [Logs](logs/) preserve stdout and `/usr/bin/time -p` results. From this directory, run `python3 replay.py` to rerun all scripts and compare stdout byte for byte, excluding the timing lines. The second pass recorded [peak resident sizes](logs/replay.txt) in bytes. The largest was 1,208,254,464 bytes for `compare.py`.

| Script | Wall seconds | User seconds | System seconds |
|---|---:|---:|---:|
| [astra/join.py](astra/join.py) · [output](logs/join.txt) | 0.97 | 0.95 | 0.01 |
| [astra/crosscheck.py](astra/crosscheck.py) · [output](logs/crosscheck.txt) | 2.20 | 2.17 | 0.02 |
| [astra/verify.py](astra/verify.py) · [output](logs/verify.txt) | 0.06 | 0.05 | 0.00 |
| [astra/triples.py](astra/triples.py) · [output](logs/triples.txt) | 9.94 | 9.58 | 0.08 |
| [astra/graph.py](astra/graph.py) · [output](logs/graph.txt) | 4.93 | 4.86 | 0.05 |
| [seeds.py](seeds.py) · [output](logs/seeds.txt) | 50.79 | 49.48 | 0.16 |
| [graph.py](graph.py) · [output](logs/graph-independent.txt) | 4.02 | 3.90 | 0.11 |
| [brute.py](brute.py) · [output](logs/brute.txt) | 4.12 | 4.10 | 0.02 |
| [extras.py](extras.py) · [output](logs/extras.txt) | 4.02 | 3.96 | 0.05 |
| [low.py](low.py) · [output](logs/low.txt) | 18.98 | 18.77 | 0.08 |
| [compare.py](compare.py) · [output](logs/compare.txt) | 23.76 | 23.30 | 0.27 |

The comparison run includes instrumentation and separate graph traversals. The standalone times exclude instrumentation.
