# Cost of extending the Collatz convergence verification

Prepared 2026-12-14 for the public Collatz project. Prices and live pages were fetched on 2026-12-13.
Scripts beside this file: `cost_model.py` (every number in the tables below) and `rs_sieve_check.py`
(a soundness check on an unpublished tool, see Q3). Run both with `python3 -I <script>`.

**Units.** "Verified below X" means every n < X reaches 1. A *work unit* (WU) is Bařina's block of
2^40 consecutive numbers. The frontier is 2075·2^60 (claim C06): Bařina's status feed on 2026-12-13
gives `verified_up_to_times_2_60: 2075` and lowest incomplete work unit 2,175,982,616, which is 2075.18·2^60.
"Reported" below means a figure printed in a source. "Inferred" means my arithmetic on reported figures.

## Bottom line

| Target (every n < X reaches 1) | Extra numbers | Route L: Bařina's linear GPU code, low / central / high | Route A: Angeltveit's 2026 algorithm, low / central / high |
| --- | --- | --- | --- |
| (a) X = 3781·2^60 ≈ 2^71.88 | 1.97e21 (1.79e9 WU) | $171k / $233k / $1.03M | $2.1k / $3.7k / $23k (re-verifies from 0 to 2^72) |
| (b) X = 28955·2^60 ≈ 2^74.82 | 3.10e22 (2.82e10 WU) | $2.7M / $3.7M / $16M | $14k / $27k / $183k (to 2^75) |
| (c) X = 44247·2^60 ≈ 2^75.43 | 4.86e22 (4.42e10 WU) | $4.2M / $5.8M / $25M | $27k / $52k / $366k (to 2^76) |

Low = optimistic speed × $0.34/h (RTX 4090, RunPod community cloud). Central = central speed × $0.34/h.
High = pessimistic speed × $0.89/h (RTX 4090, RunPod secure cloud). Renting H100s on AWS on demand costs
about 10× the "high" column (for example $9.8M for (a) on route L). Route A is the
algorithm of Angeltveit (arXiv:2602.10466, Feb 2026). It is unrefereed and has not been run past 2^60. Its
cost model is an extrapolation of the author's own timings (see Q2). Route L is well measured but costs about 60–100× more.

**Recommendation (plain language).** Do not pay to extend Bařina's search number by number. Even the
smallest target, (a), costs about a quarter of a million dollars in rented consumer GPUs. On 512 GPUs it takes
about two months. Targets (b) and (c) cost millions of dollars and take years. A newer published method (Angeltveit 2026) claims to
check the same ranges about 100 times more cheaply. Under that claim, (a) costs a few thousand dollars and (c) about
$50k (range $27k–$370k). The catch is that nobody has yet run or audited it beyond 2^60. The cheapest sensible plan has three steps.
(1) Ask Angeltveit and Bařina what they are already running. Angeltveit has split the job into pieces for
volunteers, and Bařina has supercomputer time and an idle search front. (2) Independently run Angeltveit's
code to 2^72, with a second implementation or sampled re-runs for cross-checking. That costs about $4k and takes about a week on 64 RTX 4090s. It gives
target (a) and an independent re-check of Bařina's 2^71 together. (3) Fund (c) only if step 2 audits clean, and
publish it with per-piece checksums so that it can be cited. Target (a) alone does not raise the cycle-length
bound. It only removes the dependence on Hercher's extra search (theorem F6). The 6.5× jump in the bound needs (b) with N13, or (c).

## Q1. What reaching 2^71 cost (Bařina)

Sources: D. Bařina, *Improved verification limit for the convergence of the Collatz conjecture*, J. Supercomput.
81:810 (2025), 14 pp., open access (author copy https://fit.vut.cz/research/result-file/c197809/298514/s11227-025-07337-0.pdf;
page numbers are "Page x of 14"). Also D. Bařina, *Convergence verification of the Collatz problem*,
J. Supercomput. 77:2681–2688 (2021), author copy https://fit.vut.cz/research/result-file/c168171/280316/Barina2020_Article_ConvergenceVerificationOfTheCo.pdf
(cited by page of that 10-page PDF). Code: https://github.com/xbarin02/collatz (the paper cites commit 53c2a06).

**Algorithm (reported).**
- The paper tracks the trajectory on n+1 so that runs of odd steps become one multiplication by a power of 3 (taken from a small
  table) and runs of even steps become a count-trailing-zeros and a shift. "the average number of iterates computed in a
  single step ... is 4" (2025, p. 4). The program stops once the trajectory drops below the start ("convergence", not reaching 1;
  that is enough by induction because numbers are checked in ascending order).
- 2^k sieve: a 1-bit table marking residues mod 2^k that must be tested. "the sieve size 2^34 is optimal for the CPU
  implementation, while the size 2^24 is optimal for GPUs" (2025, p. 10, Table 4). On the GPU the time per 2^40
  is 6.0532 s with a 2^16 sieve, **5.0139 s with 2^24** and 5.2693 s with 2^32 (Table 4b, p. 10). The sieve is made of "only fifty
  constantly repeated 64-bit patterns", stored as 8-bit indices (p. 9).
- 3^k sieve: numbers 3n+2 are skipped. A mod-3 sieve removes 33.33% of starting values and a mod-9 sieve 44.44% (Table 1, p. 6). On the
  GPU 3^1 is fastest: 4.0477 s against 4.2992 s for 3^2 (Table 6, p. 11).
- 128-bit arithmetic: "The GPU code is written in OpenCL (both NVIDIA and AMD are supported), whereas the CPU code is
  written in C. The code uses 128-bit integer compiler extensions. The CPU worker uses the GMP library to resolve
  computation above 128 bits" (p. 7). Above 2^68, path records peak above 2^128 (the record at 2,358,909,599,867,980,429,759 peaks at a
  139-bit value, https://pcbarina.fit.vutbr.cz/path-records.htm), so the multi-precision fallback is used for real.
- Solving 2^k congruence classes together speeds up the CPU 3.27× but does not help the GPU (Table 7, p. 11).

**Throughput (reported).**
- Best GPU pipeline: **4.2248 s per 2^40 numbers on an NVIDIA GeForce RTX 2080 Ti** (Table 9, p. 12; the
  evaluation hardware is the "AMD Ryzen Threadripper 2990WX and NVIDIA GeForce RTX 2080 Ti", p. 9). Inferred:
  2^40 / 4.2248 = 2.60e11 numbers/s ≈ 2^37.92 per GPU. Angeltveit computes the same 2^37.9.
- Best CPU pipeline: 220.0285 s per 2^40 (Table 8, p. 12). "our best GPU implementation is 52.1× faster than the best
  CPU implementation"; "The total speedup ... is 1 335.9×" (p. 12).
- 2021 paper: "4.2 × 10^9 128-bit numbers per second on Intel Xeon Gold 5218" (single-threaded) and "2.2 × 10^11 ...
  on NVIDIA GeForce RTX 2080" (abstract, p. 1; Table 1, p. 6).
- Live project page (2026-12-13): "On modern GPUs, verification of one work unit takes 5 seconds on average"
  (https://pcbarina.fit.vutbr.cz/).

**Total compute and hardware (reported).**
- "During our verification, we consumed **12 395 CPU-years** (average time per solving a single work unit is 6 min
  and 25 s) and **159 GPU-years** (average time is 7 s). This includes even very slow machines." (p. 9)
- Hardware: MetaCentrum (CESNET, "up to 2 000 CPUs cores"), IT4Innovations Karolina ("128 cores per node (AMD Zen 2
  EPYC 7H12)") and LUMI ("eight AMD MI250X GPUs per node") (p. 9). Table 3 (p. 9, "Measured at the end of May
  2023") reports throughput from 7.7097 WU/s (1,949 CPU workers) up to **66.0541 WU/s** (MetaCentrum + 52 LUMI nodes:
  1,445 CPU and 416 GPU workers).
- Wall time: started 2019-09-04, 2^68 on 2020-05-07, 2^69 on 2021-12-10, 2^70 on 2023-07-09, 1.5·2^70 on 2023-11-03,
  **2^71 on 2025-01-15** (Table 10, p. 12). The server manages 2^32 work units, "which allows up to 2^72 numbers to be
  explored". Each unit's record is 322 bits, 161 GB in all (p. 7).

**Inferred from the above.**
- One LUMI GPU worker (one MI250X die) does 5.4–6.9 s per WU. I subtracted the CPU share, using the MetaCentrum-only row's 0.00396 WU/s per CPU
  worker, from the Table 3 rows with GPUs. That is close to the RTX 2080 Ti's 4.2 s.
- 159 GPU-years at 7 s per WU is about 7.2e8 WU, and 12,395 CPU-years at 385 s per WU is about 1.0e9 WU. Together that is 1.7e9 of the 2^31 = 2.1e9 WU
  below 2^71. The ~20% gap is unexplained (the paper does not say what period the totals cover).
- From 2^70 to 2^71 (2^30 WU) took 556 days, an average of 22 WU/s.
- In today's terms the 159 GPU-years are about 1.4M GPU-hours of mixed, mostly AMD MI250X time. That was free to the
  project through Czech and EuroHPC allocations (acknowledgement, p. 13). No money figure is reported.

## Q2. Scaling to the three targets

**Why these targets.** In a nontrivial cycle, the verified range is a lower bound on the minimum element. That bound feeds
the Eliahou/Hercher inequality on |L log 2 − K log 3|. Hercher (J. Integer Seq. 26 (2023) Art. 23.3.5; arXiv:2201.00406v3
abstract) shows that verification up to 1536·2^60 = 3·2^69 plus his extra computer search gives K ≥ 1.375·10^11 odd terms. In the project's
units that is a shortcut-map period of 217,976,794,617 (C08). Bařina quotes the same bound as a "length of a non-trivial cycle" of 355 504 839 929
(p. 12). That length counts the 3n+1 and n/2 steps separately: 355,504,839,929 = 217,976,794,617 + 137,528,045,312.
- (a) 3781·2^60: theorem F6 gives 217,976,794,617 without Hercher's search. The bound does not move. The gain is
  independence from an unrepeated external computation.
- (b) 28955·2^60 with N13, or (c) 44247·2^60 alone (F5): shortcut period at least 1,411,629,234,715. Angeltveit
  (§1) states the same bound from 2^75 "using the techniques in [Hercher]": "length at least 2 302 268 119 908, ... a 6.5-fold
  improvement". That number equals 1,411,629,234,715 + 890,638,885,193 odd steps, so the two agree once the units are converted.

**Route L assumptions (Bařina's code, linear from the frontier).**
- Seconds per WU on an RTX 2080 Ti: low 4.0477 (Table 6), central 4.2248 (Table 9), high 5.0 (the RTX 2080 figure from 2021 and the project page).
- Hardware scaling (assumption). The kernel is 64/128-bit integer work emulated with 32-bit integer multiply-adds,
  so I scale by SM count × boost clock at 64 INT32 multiply-adds per SM per clock. The SM counts and clocks are vendor spec values
  that I did not re-fetch. Ratios to the RTX 2080 Ti (68 SM, 1.545 GHz): RTX 4090 (128 SM, 2.52 GHz) **3.07×**, RTX 5090
  (170 SM, 2.41 GHz) **3.89×**, H100 SXM (132 SM, 1.98 GHz) **2.49×**. On top of that the speed is multiplied by 1.3 / 1.0 / 0.7
  (low / central / high cost). This covers the 2 MB sieve fitting in a large L2 cache on one side, and OpenCL 128-bit emulation and
  count-trailing-zeros throughput on new architectures on the other. Central RTX 4090: 1.38 s per WU, about 2^39.5 numbers/s.
- Route L to (b) or (c) also needs Bařina's server widened past its 2^32-unit (2^72) address space (p. 7).

**Route A assumptions (Angeltveit, arXiv:2602.10466v1, §1.1; code https://github.com/vigleik0/collatz).**
- Reported: an RTX 3060 checked all n < 2^50 in 166 s, n < 2^55 in 3636 s and n < 2^60 in 24.4 h. "We estimate that it would take
  approximately 500 years of CPU time to verify ... n < 2^72. Running on a GPU it would take somewhere in the range of 1-8
  years". "With this algorithm it should be possible to verify convergence for n < 2^77 with similar computer resources as
  what Barina used to verify convergence for n < 2^71."
- The algorithm verifies from 0 to 2^N and "cannot easily be adapted to check an interval [K,L]". Each run therefore
  re-verifies Bařina's whole range, which is an advantage for trust. I price the power of two at or above X. Pricing X exactly assumes the top bits can be cut, and is
  shown in `cost_model.py` output only.
- Cost per extra bit: low 1.89 (the measured 2^55→2^60 step), central 1.942 (reproduces the author's 8 RTX-3060-years
  for 2^72), high 2.0 (no further gain). GPU scaling uses the same INT32 model: RTX 4090 = 6.48× RTX 3060. The author says an
  RTX 5090 has "about 8 times the 32-bit integer arithmetic performance", and the model gives 8.2×. Architecture factor 1.25 / 1.0 / 0.6.
- Caveat (inferred): the author treats the RTX 3060 and RTX 2080 Ti as having "similar theoretical performance". That holds for FP32. For
  INT32 the 2080 Ti is about 2.1× faster, so if the kernel is integer-bound his 50–100× speedup claim would be about 2× too
  modest. My central case already uses the INT32 model.

**GPU-hours (central), from `cost_model.py`.**

| Target | Route | RTX 4090 | RTX 5090 | H100 SXM |
| --- | --- | --- | --- | --- |
| (a) | L | 684k | 539k | 844k |
| (a) | A (to 2^72) | 10.8k | 8.5k | 13.4k |
| (b) | L | 10.8M | 8.5M | 13.3M |
| (b) | A (to 2^75) | 79k | 63k | 98k |
| (c) | L | 16.9M | 13.3M | 20.9M |
| (c) | A (to 2^76) | 154k | 121k | 190k |

Low/high range on GPU-hours: route L −26% / +70%; route A about −45% / +140% to +170%.

**Prices (fetched 2026-12-13).**

| Offer | $/GPU-h | Source |
| --- | --- | --- |
| RTX 4090, community / secure | 0.34 / 0.89 | https://www.runpod.io/gpu-models/rtx-4090 |
| RTX 5090, community / secure | 0.69 / 1.39 | https://www.runpod.io/gpu-models/rtx-5090 |
| H100 SXM / PCIe on demand (no spot offered) | 4.39 / 2.89 | https://www.runpod.io/pricing ("Updated December 11, 2026") |
| H100 SXM on demand (1–8 GPU) | 4.59–4.89 | https://lambda.ai/pricing |
| AWS p5.48xlarge (8×H100) on demand / spot | 6.88 / 3.46 ($55.04 / $27.70 per instance) | https://instances.vantage.sh/aws/ec2/p5.48xlarge |
| AWS p5 Capacity Blocks | 5.97 | https://aws.amazon.com/ec2/capacityblocks/pricing/ |

Vast.ai advertises interruptible instances as "50%+ cheaper" than on demand (https://vast.ai/pricing), but no per-GPU rate was captured.
The work comes in short pieces (about 1–2 s per WU on route L; small cases on route A), so preemptible capacity is fine.
Whether 512 community 4090s can be rented at once is unverified.

**Cloud cost (central GPU-hours).**

| Target | Route | 4090 comm. $0.34 | 4090 secure $0.89 | 5090 comm. $0.69 | H100 spot $3.46 | H100 RunPod $4.39 | H100 AWS $6.88 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| (a) | L | $233k | $609k | $372k | $2.92M | $3.70M | $5.81M |
| (a) | A | $3.7k | $9.6k | $5.9k | $46k | $59k | $92k |
| (b) | L | $3.66M | $9.59M | $5.86M | $46.0M | $58.4M | $91.5M |
| (b) | A | $27k | $71k | $43k | $339k | $430k | $674k |
| (c) | L | $5.75M | $15.0M | $9.19M | $72.2M | $91.6M | $143.5M |
| (c) | A | $52k | $137k | $84k | $658k | $835k | $1.31M |

Consumer GPUs are about 10× cheaper per unit of this integer work than H100s. The H100's tensor cores and HBM do not help here.

**Wall time, RTX 4090, central.**

| Target | Route | 8 GPUs | 64 GPUs | 512 GPUs |
| --- | --- | --- | --- | --- |
| (a) | L | 9.8 y | 1.2 y | 56 d |
| (a) | A | 56 d | 7 d | 1 d |
| (b) | L | 154 y | 19 y | 2.4 y |
| (b) | A | 1.1 y | 52 d | 6 d |
| (c) | L | 241 y | 30 y | 3.8 y |
| (c) | A | 2.2 y | 100 d | 13 d |

For comparison, Bařina's own fleet at its Table 3 peak (66 WU/s) would take 0.9 y for (a), 13.5 y for (b) and 21 y for (c).
At its 2024-09 to 2025-11 average of about 10 WU/s (inferred, below) it would take 5.7 y, 89 y and 140 y.

## Q3. Is anyone already running past 2^71?

- **Bařina's linear search has stalled at 2075·2^60 (inferred from archived status feeds).** Snapshots of
  https://pcbarina.fit.vutbr.cz/json.php in the Wayback Machine show the lowest incomplete WU at
  1,806,599,375 on 2024-09-08 (1722·2^60) and 2,175,975,546 on 2025-11-12, which averages 10 WU/s. Since then it moved only to
  2,175,982,616, a gain of 7,070 WU, all of it in September 2026. It was unchanged through 2025-11 to 2026-08 and again from 2026-09-25 to 2026-12-13. The lowest *unassigned* unit equals the lowest incomplete one,
  so no work is out with workers. After 2^71 (2025-01-15) the rate fell to about 1 WU/s.
- **His effort has moved to an unpublished "Recursive sufficiency" (rs) tool** (commit a8818ed, 2025-09-05; rs-server
  2025-11-10; IT4I Karolina and Barbora job scripts and a new server port in 2026-09/10; latest commit 2026-10-15). As written,
  `src/rs-worker/rs-worker.c` tests the 2^T numbers 4·3^T + 3 + 4·Σa_i3^i (a_i ∈ {0,1}) and prints "all numbers below
  4·3^(T+1)+2 are now verified", given that everything below 4·3^T+2 was verified before. Taken literally, that would cost about X^0.63 and make every
  target trivial. `rs_sieve_check.py` shows that this literal reading is **not sound** for small T. For T = 1 it tests only 15 and 19 but
  claims everything below 38. It has no structural witness for 27, whose trajectory stays above 27 for its first 58 steps of the shortcut map. Every T ≤ 8 leaves
  hundreds to thousands of untested numbers without a witness. I am probably misreading an unfinished tool (no paper or documentation exists), so
  it is no basis for costing. It is, however, a strong reason to ask Bařina what he is doing before spending anything. The server config sets TARGET = 40,
  a range near 2^65–2^67 that is already verified, which suggests validation runs.
- **Angeltveit** has public CUDA, OpenCL and Rust code (4 stars, 19 commits). Its README says "With a Nvidia RTX 3060 verification up to 2^60 takes
  about 24 hours". His paper splits the problem "into 55, 1 168, or 278 699 separate cases" for distributed computing and
  names 2^75 as "a more modest goal". I found no evidence of a run past 2^60.
- **BOINC "Collatz Conjecture" (Jon Sonntag, 2009–about 2021).** It searched upward from about 2^71 for counterexamples or record
  delays, not exhaustive convergence. Bařina (2021 paper, PDF p. 3): "No information can be found regarding whether all numbers
  up to that limit have indeed be[en] checked". The project is described as defunct (boincsynergy.ca wiki: "was"). A BOINC forum thread is
  titled "results of the BOINC Collatz project are invalid" (search snippet only; the thread needs a login). It is not usable.
- Others: yoyo@home reached 87·2^60 in 2017, with each number checked twice (2025 paper p. 3). Honda et al. handle 64-bit numbers only. hellpig/collatz
  claims fast CPU and GPU codes but "I have not run this code on a supercomputer". No other run past 2^71 turned up in searches
  (Dec 2026). Recent papers and Lean projects (formal-conjectures, Hexagon m ≤ 100, Alick m ≤ 101) all assume Bařina's 2^71.

## Q4. Trust: how such a run is audited, and what makes it citable

What exists today:
- **Bařina:** each WU returns a 64-bit checksum, the sum of all α (odd-step run lengths), "proof of work" (2025 p. 7;
  2021 PDF p. 6: "so that the results can be independently verified"). It also returns the offset of the maximum, the 128-bit overflow count,
  the time and the client ID. The server rejects a zero checksum and checks that the checksum's high bits fall in the band expected
  for each sieve configuration (`src/server/server.c`, around lines 527–545). That catches skipped or truncated units, not subtle
  arithmetic errors. Path records found are compared with earlier tables. **No systematic double-checking of units is
  reported.** By contrast, yoyo@home checked every number twice (2025 p. 3). The code is open source with a cited commit. The result
  is refereed only as a description: the referee cannot re-run 2^71.
- **Angeltveit:** the GPU and CPU builds compute the same hash and are compared "for a random sample of inputs". The program reproduces every path
  record below 2^60. The Rust code "does not contain any error checking" (§1.1).

What a citable extension needs (proposal):
1. A written algorithm with a soundness argument for every sieve. The sieves are the load-bearing part: they skip about 99.9% of numbers.
   The sieve-generation logic is small enough to check independently, and could even be done in Lean. The project's Lean results already take
   `VerifiedBelow X` as a hypothesis, so a citable source for X is exactly what is missing.
2. Open code pinned to a commit, run reproducibly in containers. Sieve tables are rebuilt from source and their hashes published.
3. A per-unit ledger of (range or case id, checksum, maximum, overflow count, implementation, hardware), with an
   aggregate hash, published with the paper.
4. Redundancy:
   - a full double run on different hardware (doubles the cost: route A (c) about $105k central), or
   - a random 2–5% re-run with a second implementation, plus a re-run of every unit that reported an overflow or an anomalous checksum.
   - Consumer GPUs have no server-grade ECC, which argues for the full double run.
5. Cross-implementation agreement. Run route A from 0 and compare checksums, maxima and path records with Bařina's tables up to 2^71.
   Any disagreement is a bug in one of the two.
6. A preprint (arXiv math.NT) with the ledger, then a journal note in the style of Bařina's. Coordinating with Bařina or Angeltveit
   would make the result their verification extended, rather than a third uncorroborated claim.

## Assumptions and limits

- GPU speed ratios come from a spec-sheet integer model, not from benchmarks. Before spending more than about $1k, benchmark both
  codes for one hour on a rented 4090 and an H100. That replaces the low/high bands and costs under $10.
- Route A figures extrapolate one author's timings from 2^60 to 2^76. The per-bit factor drives most of the spread
  (1.89^16 versus 2.0^16 is a factor of 2.5).
- Prices are list prices on 2026-12-13. Academic allocations (EuroHPC, NAIRR) or volunteer computing could make the cost close to zero.
  That is how Bařina paid for 2^71.
- The low/central/high envelope uses RTX 4090 prices. H100 rates make every figure about 10× higher.
