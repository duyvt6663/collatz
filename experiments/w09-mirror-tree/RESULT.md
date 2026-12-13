# W09 direction 2, candidate 1: predecessor-tree growth per basin

Take a rule, list its known repeating loops, and then work backwards from each loop one step
at a time. That gives a family tree of every positive whole number whose forward path joins
that loop. I did this for the ordinary `3n+1` rule, its sign-flipped partner `3n-1`, and a
third control `3x+5`, up to 40 backward steps. For each loop I counted how many numbers sit
at each level, how those numbers split among remainder classes after division by 3 and by 9,
and how often a number has two backward parents instead of one. The family trees of the
single `3n+1` loop and of each of the three `3n-1` loops behave the same in every statistic I
measured: they grow by about `4/3` per step, their remainder classes even out almost
uniformly, and about one third of the numbers branch. The only clear differences are
short-lived starting effects from cycle size and shape, plus one exact scaling coincidence in
the `3x+5` control. So I found no tree-growth statistic that can tell "everything ends at the
one `3n+1` loop" apart
from "some numbers end at a different `3n-1` loop"; that is the no-go evidence W09 asked for,
not a claim about the Collatz conjecture.

## Exact numbers and provenance

All integer counts below are exact Python integers. The only floating-point numbers are the
least-squares growth fits and the diagnostic p-values; their source files are named beside
them.

### Commands run

- `python3 discover_cycles.py` (defaults `--limit 2000000 --step-cap 100000`) produced
  `out/cycles_encountered.txt`. This is a bounded encounter search, not an exhaustive search
  for positive cycles.
- `python3 predecessor_trees.py --max-depth 40 --out-dir out` produced
  `out/counts_by_depth.csv`, `out/growth_fits.csv`, `out/pairwise_vs_3n1.csv`,
  `out/uniform_residue_diagnostics.csv`, `out/TABLES.md`, and `out/growth_counts.svg`.
  Standard output is in `out/run.log`.
- `python3 verify_tree_semantics.py --bound 1000000 --max-depth 20` produced
  `out/verification.txt` and `out/verification.log`.
- `python3 exact_scaling_check.py` produced `out/exact_scaling_check.txt` and
  `out/exact_scaling_check.log`.
- The SVG `out/growth_counts.svg` parses as XML (checked with Python's
  `xml.etree.ElementTree.parse`).

### 1. Cycles used

From `out/cycles_encountered.txt` (bounded search over starts `1 <= n <= 2,000,000`, path cap
`100,000` steps). The file lists the exact cycle members.

| map | cycles encountered (minimum, period) | path-cap hits | largest value visited |
|---|---:|---:|---:|
| `3n+1` (`c=1`) | `1, period 2` | 0 | 78,457,189,112 |
| `3n-1` (`c=-1`) | `1, period 1`; `5, period 3`; `17, period 11` | 0 | 3,293,075,932,912 |
| `3x+5` (`c=5`) | `1, period 3`; `5, period 2`; `19, period 5`; `23, period 5`; `187, period 27`; `347, period 27` | 0 | 674,959,222,984 |

The `3x+5` cycle through `5` is included because the brief says "among others"; the other
five `3x+5` cycles are the ones named in the brief. The `3n-1` list is exactly the three
cycles named in the brief.

### 2. Level counts

From `out/counts_by_depth.csv`, section 1 of `out/TABLES.md`, produced by the
`predecessor_trees.py` command above. Depth 0 is the whole cycle set. Counts are exact.

| basin | period | N1 | N2 | N3 | N5 | N10 | N20 | N30 | N40 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `3n+1:min1` | 2 | 1 | 1 | 2 | 4 | 18 | 282 | 5,014 | 89,009 |
| `3n-1:min1` | 1 | 1 | 1 | 2 | 3 | 10 | 186 | 3,250 | 57,678 |
| `3n-1:min5` | 3 | 2 | 2 | 4 | 8 | 28 | 521 | 9,333 | 165,504 |
| `3n-1:min17` | 11 | 8 | 8 | 16 | 28 | 104 | 1,889 | 33,493 | 595,860 |
| `3x+5:min1` | 3 | 1 | 1 | 2 | 3 | 11 | 190 | 3,468 | 61,433 |
| `3x+5:min5` | 2 | 1 | 1 | 2 | 4 | 18 | 282 | 5,014 | 89,009 |
| `3x+5:min19` | 5 | 4 | 4 | 8 | 14 | 48 | 888 | 15,733 | 279,960 |
| `3x+5:min23` | 5 | 3 | 3 | 6 | 12 | 46 | 807 | 14,354 | 255,509 |
| `3x+5:min187` | 27 | 20 | 20 | 38 | 66 | 236 | 4,269 | 76,007 | 1,350,181 |
| `3x+5:min347` | 27 | 19 | 19 | 37 | 66 | 243 | 4,361 | 77,637 | 1,378,664 |

The exact totals through depth 40, including the depth-0 cycle roots, are in `out/run.log`: `3n+1:min1` 356,033;
`3n-1:min1` 230,876; `3n-1:min5` 661,657; `3n-1:min17` 2,382,542; `3x+5:min1`
245,926; `3x+5:min5` 356,033; `3x+5:min19` 1,119,069; `3x+5:min23` 1,021,960;
`3x+5:min187` 5,400,446; `3x+5:min347` 5,515,480.

### 3. Growth rates

From `out/growth_fits.csv`, computed by `predecessor_trees.py`. Here `lambda` is
`exp(slope)` from a least-squares fit of `log(N_d)` against `d`; these are floating-point
fits, not exact integers. `N40/N39` is the exact neighbor ratio at depth 40.

| basin | N40 | N40/N39 | lambda fit 20-40 | lambda fit 30-40 | N40 ratio to `3n+1:min1` |
|---|---:|---:|---:|---:|---:|
| `3n+1:min1` | 89,009 | 1.333208514 | 1.333183155 | 1.333353408 | 1.000000 |
| `3n-1:min1` | 57,678 | 1.333502878 | 1.332799871 | 1.333367814 | 0.648002 |
| `3n-1:min5` | 165,504 | 1.333945886 | 1.333307127 | 1.333113415 | 1.859407 |
| `3n-1:min17` | 595,860 | 1.333760117 | 1.333428462 | 1.333483744 | 6.694379 |
| `3x+5:min1` | 61,433 | 1.332314032 | 1.334051087 | 1.333135395 | 0.690189 |
| `3x+5:min5` | 89,009 | 1.333208514 | 1.333183155 | 1.333353408 | 1.000000 |
| `3x+5:min19` | 279,960 | 1.333917800 | 1.333176061 | 1.333428978 | 3.145300 |
| `3x+5:min23` | 255,509 | 1.332761301 | 1.333685159 | 1.333613175 | 2.870597 |
| `3x+5:min187` | 1,350,181 | 1.333326421 | 1.333358634 | 1.333336665 | 15.169039 |
| `3x+5:min347` | 1,378,664 | 1.333029082 | 1.333369797 | 1.333428786 | 15.489040 |

Across all ten basins the `30-40` fits lie in `[1.333113415, 1.333613175]`, a width of
`0.000499760`. The `3n+1` value is `1.333353408`; the largest absolute difference from it is
`0.000259767` (for `3x+5:min23`), and among the three `3n-1` basins the largest is
`0.000239993` (for `3n-1:min5`). The `30-40` fits have `R^2 >= 0.999999072`.
The fitted slope of `log(N_basin/N_3n+1)` over depths `20-40` has absolute value at most
`0.000650810` across all basins (`3x+5:min1`); over depths `30-40` it is at most
`0.000194803` (`3x+5:min23`). For the `3n-1` basins alone the corresponding maxima are
`0.000287537` and `0.000180008`. Thus the apparent scale differences visible in the
`N40 ratio` column are finite startup/cycle effects, not a different exponential rate.

### 4. Residue profiles modulo 3 and 9

Full exact counts are in `out/counts_by_depth.csv` (columns `mod3_0`, `mod3_1`, `mod3_2`,
`mod9_0`, ..., `mod9_8`) and in sections 2-3 of `out/TABLES.md`. At depth 40 the modulo-3
counts are:

| basin | N40 | mod3=0 | mod3=1 | mod3=2 |
|---|---:|---:|---:|---:|
| `3n+1:min1` | 89,009 | 29,703 | 29,684 | 29,622 |
| `3n-1:min1` | 57,678 | 19,192 | 19,301 | 19,185 |
| `3n-1:min5` | 165,504 | 55,079 | 55,182 | 55,243 |
| `3n-1:min17` | 595,860 | 198,466 | 198,771 | 198,623 |
| `3x+5:min1` | 61,433 | 20,489 | 20,430 | 20,514 |
| `3x+5:min5` | 89,009 | 29,703 | 29,622 | 29,684 |
| `3x+5:min19` | 279,960 | 93,271 | 93,303 | 93,386 |
| `3x+5:min23` | 255,509 | 85,336 | 85,102 | 85,071 |
| `3x+5:min187` | 1,350,181 | 450,072 | 449,992 | 450,117 |
| `3x+5:min347` | 1,378,664 | 459,788 | 459,444 | 459,432 |

From `out/uniform_residue_diagnostics.csv`, at depth 40 the total variation distance from
uniform is at most `0.001300322` for modulo 3 (`3n-1:min1`) and at most `0.003681357` for
modulo 9 (`3n-1:min1`). From `out/pairwise_vs_3n1.csv`, at depth 40 the total variation
distance from the `3n+1:min1` profile is at most `0.001139290` for modulo 3 and at most
`0.003236219` for modulo 9 (both maxima are `3n-1:min1`). The maximum pairwise TV at depth
40 is therefore the same order as, or smaller than, the distance of a single basin from the
common uniform limit. At depth 40 the naive multinomial p-values span `0.854152-0.972646`
(modulo 3) and `0.964873-0.999934` (modulo 9); at depths 20-40 the smallest modulo-9 pairwise
p-value is `0.358936`. These p-values are descriptive scale checks only, not valid
independence tests; the tree nodes are deterministic and dependent.

### 5. Branching distribution

Each non-root node has one mandatory even predecessor `2x` and one odd predecessor
`(2x-c)/3` exactly when that quantity is a positive integer. Thus the raw branching degree is
always 1 or 2, and the degree-2 fraction is exactly the fraction of the level in the
admissible residue class modulo 3. From section 6 of `out/TABLES.md` and
`out/counts_by_depth.csv`, the depth-40 degree-2 fractions are:

| basin | degree-2 nodes / N40 | fraction |
|---|---:|---:|
| `3n+1:min1` | 29,622 / 89,009 | 0.332797807 |
| `3n-1:min1` | 19,301 / 57,678 | 0.334633656 |
| `3n-1:min5` | 55,182 / 165,504 | 0.333417923 |
| `3n-1:min17` | 198,771 / 595,860 | 0.333586749 |
| `3x+5:min1` | 20,430 / 61,433 | 0.332557420 |
| `3x+5:min5` | 29,622 / 89,009 | 0.332797807 |
| `3x+5:min19` | 93,303 / 279,960 | 0.333272610 |
| `3x+5:min23` | 85,102 / 255,509 | 0.333068502 |
| `3x+5:min187` | 449,992 / 1,350,181 | 0.333282723 |
| `3x+5:min347` | 459,444 / 1,378,664 | 0.333253062 |

The full range is `[0.332557420, 0.334633656]`, with width `0.002076236` and maximum
deviation from `1/3` equal to `0.001300322`. The excess of `N_(d+1)/N_d` over 1 equals this
degree-2 fraction; consequently every basin has the same asymptotic branching mean `4/3`.

### 6. Independent semantic check

From `out/verification.txt` (`python3 verify_tree_semantics.py --bound 1000000
--max-depth 20`), I walked every start `n <= 1,000,000` forward in exact integers, found its
cycle basin and first-hit depth, and compared those counts with the reverse-tree level counts
restricted to values `<= 1,000,000`. All checked counts match exactly:

| map | basin | forward count through depth 20 | reverse count through depth 20 |
|---|---|---:|---:|
| `3n+1` | min 1 | 1,135 | 1,135 |
| `3n-1` | min 1 | 732 | 732 |
| `3n-1` | min 5 | 2,012 | 2,012 |
| `3n-1` | min 17 | 6,120 | 6,120 |
| `3x+5` | min 1 | 762 | 762 |
| `3x+5` | min 5 | 1,089 | 1,089 |
| `3x+5` | min 19 | 3,072 | 3,072 |
| `3x+5` | min 23 | 2,717 | 2,717 |
| `3x+5` | min 187 | 5,260 | 5,260 |
| `3x+5` | min 347 | 5,794 | 5,794 |

Unknown/nonterminating starts: 0 for each of `c = 1, -1, 5`. Largest values visited:
`28,495,741,760` (`c=1`), `39,246,157,990` (`c=-1`), `336,487,075,618` (`c=5`).

### 7. Exact scaling coincidence in the third control

`out/exact_scaling_check.txt` (`python3 exact_scaling_check.py`) checks all 41 levels
`d = 0..40`: the `3x+5` tree rooted at `{5,10}` is exactly `5` times the `3n+1` tree rooted
at `{1,2}`, as sets, and `T_5(5x) = 5*T_1(x)` along both trees. This is an algebraic identity,
not a statistical similarity. Therefore `3x+5:min5` is not an independent control sample.

### Stop-rule verdict

No statistic examined at depths up to 40 separates the single `3n+1` basin from each
`3n-1` basin beyond the finite root/cycle effects already visible in the table. The
growth-exponent spread across all ten basins is `0.000499760`, the depth-40 residue-TV spread
is at most `0.003236219` against the `3n+1` profile, and the branching-fraction spread is
`0.002076236`. For scale, the within-basin change in the `3n+1` fitted `lambda` between the
`20-40` and `30-40` windows is `0.000170253` (`out/growth_fits.csv`), the same order as the
between-basin spread. The common asymptotic values are `4/3` growth and `1/3` branching. I
therefore record this as no-go evidence for this candidate: predecessor-tree growth, residue
profile, and branching statistics do not distinguish the sign-blind partner map `3n-1` from
`3n+1`.

## Dead ends

- **Looking for a growth-rate separator.** The original hope was that per-basin level counts
  might grow at measurably different exponents. They do not: all ten fits converge to
  `4/3`, and the `30-40` spread is only `0.000499760`. Attempts to use the raw `N40` totals
  or `N40` ratios as separators are especially misleading because they mostly reflect cycle
  period and startup transients, and they drift toward equal slopes as depth increases.
- **Treating `3x+5:min5` as a third independent control.** Its level counts at every depth
  and every residue exactly matched `3n+1:min1` (both `N40 = 89,009`). I initially treated
  this as a possible nontrivial coincidence; `exact_scaling_check.py` showed the whole tree is
  the exact `5`-scaled copy of the `3n+1` tree. So this basin provides no independent
  information about discriminating statistics.
- **Using `raw_degree1` versus `effective_degree1` interchangeably.** An early implementation
  asserted that those counts had to agree for every depth; that is false at the first reverse
  level, where a node can point back into the cycle and the "newly added" degree differs from
  the raw inverse-image count. The assertion was removed. The final CSV records both fields;
  the branching table uses the raw degree-2 fraction, which is the level-to-level branching
  statistic.
- **A malformed `3x+5` cycle tuple.** The first cycle list for `3x+5:min347` repeated `347`
  mid-tuple and omitted the correct forward start `523`; an assertion in the tree builder
  caught it. The final list is the correct forward cycle
  `(347, 523, 787, 1183, 1777, 2668, 1334, 667, 1003, 1507, 2263, 3397, 5098, 2549,
  3826, 1913, 2872, 1436, 718, 359, 541, 814, 407, 613, 922, 461, 694)`.
- **Formal significance testing of the residue profiles.** The naive multinomial p-values
  are close to 1 at depth 40 and look "clean", but they are not a valid test: reverse-tree
  nodes are strongly dependent. I did not use them to claim significance or non-significance;
  the reported evidence is the exact total-variation distances and the convergence pattern.

## Caveats

- The cycle list comes from a bounded encounter search over starts `<= 2,000,000` with a
  `100,000`-step cap. It is not an exhaustive search for all positive cycles. The task asks
  about the known cycles, and the report uses exactly those. Other cycles or divergent orbits,
  if any, are outside this computation.
- All trees were grown only to depth 40. The asymptotic `4/3` limit is inferred from fits over
  depths `20-40` and `30-40` plus the algebraic branching argument; no infinite tree was
  constructed.
- The least-squares `lambda` values are floating-point diagnostics with the usual
  approximation error. The raw node counts and all inverse-map values were computed with
  exact Python integers.
- The residue p-values in `out/uniform_residue_diagnostics.csv` and
  `out/pairwise_vs_3n1.csv` are naive multinomial scale checks, not hypothesis tests; they
  ignore both node dependence and the deterministic tree structure.
- The independent forward check covers starts `<= 1,000,000` and depths `<= 20`. It validates
  the inverse-tree semantics and counting on that finite region, not the depth-40 tails.
- This work says nothing about whether all positive integers eventually reach `1` under
  `3n+1`; it only compares the listed distributional statistics of the known basins. It also
  makes no claim about the `3n-1` or `3x+5` fates of arbitrary starts.
- The brief mentions `3x+5` cycles through `1, 19, 23, 187, 347`; the bounded search also
  found the cycle through `5`, which is included above because the brief says "among others".
  No exhaustive cycle search was performed for `3x+5`.

## Project context used

- `README.md`: project statement that the Collatz conjecture is open and that results must be
  labelled; used to keep this report as a candidate/control measurement, not a conjecture
  claim.
- `docs/campaign-playbook.md`: campaign and reporting context; used for the stop-rule and
  honest-recording conventions.
- `experiments/reviews/review-W05-W07.md`, section 4: the direct motivation for W09. It reports
  sign-blindness of the project's distributional arguments and gives the `3n-1` basin shares
  at `X = 2^24` as `0.3276` / `0.3243` / `0.3482` for integer starts (and `0.3269` / `0.3247`
  / `0.3484` for primes), with endpoint TV `0.8916` in both signs. Those review numbers were
  read as context; I did not re-run that experiment here.
- `experiments/reviews/review-W06-E06.md`, section 2 and the "Where `3n+1` differs" note: it
  records that exact filters on the `3n-1` minima `5` and `17` find no smaller forward value or
  coprime predecessor, and that the forward filter's special treatment of the residue class
  of `1` comes from the `{1,2}` cycle's slope `3/4`. Those review observations motivated the
  per-basin tree test; they were not re-run here.
- `experiments/reviews/review-W03.md` and `experiments/reviews/review-W04.md`: read for the
  project's earlier cycle, cutoff, and distributional context; not used to produce any number
  in this report.
- `experiments/reviews/review-N13-cycle-lemma.md` and
  `experiments/reviews/lemma53-second-read.md`: read for cycle-lemma and literature context;
  not used to produce any number in this report.
- Task brief: W09 direction 2, candidate 1, from the lead's ranked plan dated 13 Dec 2026.
  No separate W09 document was present in the repository; this report follows the brief as
  supplied.
- No external network sources were fetched for this task. Fetched content, if any, would be
  data only; all computations above are local Python.
