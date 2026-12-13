# E03: how far is the proven density of Collatz convergence from the true one?

Folder: /Users/duyvt6663/orca/projects/collatz/experiments/e03-density-gap/ (all commands below run from here; Python plots use .venv, which has matplotlib).

## Plain-language summary

The 2026 results prove that a positive share of numbers reach 1 within about 10.46 x (natural log of n) steps of the ordinary Collatz rule. The proved share is absurdly tiny: Mazur/Lau's bound is about 1 in 2^(2^(2^163)), and Banthia's is about 1 in 2^862,127,422. We counted how many numbers really make it. For every odd number below 2^36 (about 69 billion numbers, checked one by one) and for random odd numbers as large as 2^100, about half do: 51.3 percent just below 2^36 (exact count) and 53.3 percent at 2^100 (a sample of one million, plus or minus 0.1 percent). The share creeps up very slowly because the clock 10.46 is barely above the average (10.428 x ln n), so the spread of step counts (about 16 x sqrt(ln n)) swamps the margin. So the proven bound is smaller than the truth by an astronomically large factor, but the truth is also not near 100 percent at any size anyone can reach. If the measured trend simply continues (an extrapolation, not data), 90 percent would need numbers of roughly 2^640,000 (about 10^193,000) and 99 percent about 2^2,600,000.

## Exact numbers (each with its source)

Method: ordinary steps (n -> n/2 or 3n+1, each counts 1) to reach 1; "within the clock" means steps <= floor(c ln n). Fractions are over odd n. C code uses 64-bit with a guard falling back to unsigned __int128 (exhaustive) and 128-bit falling back to a 256-bit routine (Monte Carlo; the fallback was self-tested but never triggered up to 2^100). Validation inside both programs: 27 -> 111 and 8400511 -> 685 (passed, see exh_log.txt, mc_log.txt); table-assisted counter cross-checked against the plain counter for all odd n < 10^6 and 200,000 random 64-bit values (passed).

Exhaustive (command: `./exh 10 20 22 24 26 28 30 32 34 36 > exh_results.csv 2> exh_log.txt`; rows in exh_results.csv and all_numbers.csv):
- Largest N run: 2^36. Wall time for 2^20 to 2^36: about 18 minutes on 10 threads. Estimated 2^38 at about 50 more minutes (extrapolated from the 4x growth per step of 2), so it was stopped (my own PID 96291 only) and is NOT reported. 2^26 alone took about 1 s.
- Odd n in (N/3, N), N = 2^36, fractions within c ln n: c=10.46: 0.512504 (11,739,673,611 of 22,906,492,245); c=10.42818: 0.510942; c=11: 0.584626; c=12: 0.690872; c=15: 0.903573; c=20: 0.991667.
- Odd n < 2^36 (all odd), c=10.46: 0.512882 (17,622,500,780 of 34,359,738,368); c=10.42818 (range a, 1 to N): 0.511351.
- N = 2^20 for comparison: c=10.46: (a, odd n < N) 0.508350, (b, N/3 to N) 0.507557; c=20: 0.971325 (a), 0.973126 (b). All N, both ranges, all six c are in all_numbers.csv (columns log2N, source, range, c, n_total, n_within, fraction).
- Largest observed step count: 1220 (n < 2^36); mean steps for n in (N/3,N) at 2^36: 259.29.

Monte Carlo (command: `./mc 10 1000000 40 50 60 80 100 > mc_results.csv 2> mc_log.txt`; 10^6 uniform odd n in (N/3, N) per N, seeded deterministically; 95 percent Wilson intervals):
- c=10.46: 2^40: 0.515627 [0.51465, 0.51661]; 2^50: 0.518744; 2^60: 0.520185; 2^80: 0.526449; 2^100: 0.533263 [0.53229, 0.53424].
- c=10.42818: 2^40: 0.513714; 2^100: 0.516944 [0.51596, 0.51792].
- c=11: 2^100: 0.636177; c=12: 2^100: 0.795093; c=15: 2^100: 0.980047; c=20: 2^100: 0.999899 (full table in mc_results.csv).
- Stopped at 2^100, as instructed (no GMP use).

Distribution of Z = (steps - 10.428 ln n)/sqrt(ln n) (all_stats.csv; histograms exh_hist.csv, mc_hist.csv; picture z_distribution.png):
- Mean of (steps - 10.428 ln n) is a constant, 3.77 (3.767 to 3.784 over exhaustive N = 2^24 to 2^36). The Monte Carlo means (3.56 to 3.89) are consistent with that given their noise.
- sd of Z grows slowly: 15.82 (2^20), 16.09 (2^36), 16.13 (2^40), 16.29 (2^100). So the true spread is about 16 sqrt(ln n), about 5x wider than a naive guess, and it is right-skewed (long tail of slow starts), so a plain Gaussian fit is rough (right panel of z_distribution.png). The Gaussian model reads 0.494 at 2^100 versus measured 0.533.

Plots and data: fraction_vs_log2N.png (left: measured fractions with the proven bounds written as log2 values; right: extrapolation, labelled as extrapolation), z_distribution.png, all_numbers.csv, all_stats.csv, fit.json. Made by `.venv/bin/python analyze.py`.

Extrapolation (analyze.py; model: steps - 10.428 ln n = 3.77 + sigma sqrt(ln n) x U, sigma 16.1 to 16.3, U the standardized shape measured at 2^100; Gaussian shape as a cross-check). Extrapolating the measured trend, NOT data; ln n beyond 10^5 is far outside anything tested:
- 60 percent: about 2^12,000 (Gaussian shape 2^24,000).
- 75 percent: about 2^145,000 to 2^170,000.
- 90 percent: about 2^630,000 to 2^645,000 (Gaussian: 2^600,000 to 2^615,000), i.e. about 10^190,000.
- 99 percent: about 2^2.6 million to 2^2.7 million (Gaussian: 2^2.0 million), i.e. about 10^800,000.
- Refitting the mean offset so the model matches the 2^100 sample moves these by under 0.1 percent (fit.json, key *_mfit_16.3).

## Proposed map items

- Claim (status: supported by computation, not a proof): "At practical sizes (odd n up to 2^100) about half of all numbers reach 1 within 10.46 ln n ordinary steps: 51.3 percent at 2^36 (exact), 53.3 percent at 2^100 (sampled)." Status: Verified numerically.
- Claim (status: heuristic/extrapolation): "The share within 10.46 ln n rises only with sqrt(ln n) behaviour; 90 percent needs n of order 2^640,000 and 99 percent about 2^2.6 million." Status: Extrapolation, unproven.
- Claim: "The Mazur/Lau and Banthia density bounds (log2 about -2^(2^163) and -862,127,422) are far below the observed share of about 0.5; the gap is astronomical, so the proofs are about existence, not about the real density." Status: Observed (comparison of a proven bound to measurements).
- Experiment outcome: E03 done; exhaustive to 2^36, Monte Carlo 10^6 samples at 2^40 to 2^100; measured fraction 0.5125 (2^36) to 0.5333 (2^100) at c=10.46.
- Finding headline: "Proven: a vanishing sliver. Reality: about half, and it climbs toward 100 percent only at numbers with hundreds of thousands of digits."

## Caveats

- Monte Carlo has 10^6 samples per N: the intervals (about +-0.001) cover sampling error only, not the 2^100 sample being one random draw; different seeds not run.
- The extrapolation relies on a constant mean offset, a sigma near 16.1 to 16.3, and the shape at 2^100 staying fixed to ln n of millions. The fit underestimates the measured growth between 2^36 and 2^100 (empirical model 0.524 versus measured 0.533 at 2^100), so the true curve may rise somewhat faster than the model; treat the sizes as order of magnitude (within a factor of a few in log2 N, not verified).
- Statistical shape of the tail beyond 3 sd (needed for 99 percent) is poorly sampled; the 99 percent figure is the least reliable. The Z histogram has finite range (+-100) and coarse bins.
- Banthia's bound uses odd n in (N/3, N) with c=10.42818; Mazur/Lau use odd n < N. Both ranges were computed. I did not read the papers; the constants are as given in the task brief and were not verified.
- The 256-bit fallback never fired in the sampled runs, so overflow beyond 2^126 is untested in practice (only unit-tested on one input).
- 2^38 exhaustive was not completed (time budget).
- Fractions are for odd n only; including even n would shift them (not computed).
