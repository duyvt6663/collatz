# Review of Synchronized pairs and residue persistence in the Collatz map

Version 1.0, candidate 1, 23 December 2026. [Paper](preprint.pdf) · [Source](preprint.tex) · [Standalone checker](certify.py) · [Cross-checks](test_preprint.py)

**Status.** The authors are preparing a preprint for review. No independent mathematical review, author sign-off or arXiv submission has been recorded. The finite comparisons and the conditional implications are the claims under review. Problem 7.1 is open. This manuscript does not establish the Collatz conjecture.

## What a reader should try to disprove

| Claim | Specific check |
|---|---|
| Lemma 2.2 | Count ordered pairs including the diagonal. Each list must keep its terminal label. Check which pairs reach the trivial cycle on the extra step. In Section 5.1 the inequality would give $62\le44$ if the arrival term were omitted. |
| Lemma 2.3 | When a cutoff leaves one member of a class, verify that the next member fits under $Y_h$ or the initial run is charged once. Check disjointness of the first failing cells with the original denominators. Reverse the deletion of an even block at a fixed index. |
| Lemma 2.4 and Theorem 2.1 | Recompute the two integer minima. The $3/8$ test includes equality, the $17/50$ test excludes it. Check the sign of the squared term when $G$ is moved to the other side. |
| Theorem 1.1 and Corollary 1.2 | Locate every use of maximality and survival. Follow the finite interval through $r^3$ associated with a single hypothetical permanent miss. This implication uses neither a distributional assumption nor a choice between cycles and escape. |
| Propositions 3.1 and 4.1 | Verify that the image of each moved start can be decoded and cannot coincide with a start mapped to itself. The extremizing distribution in Section 4 is abstract. No arithmetic realization is claimed. |
| Proposition 5.1 | After subtracting the translation, allow signed integers until positivity is proved. Recheck the four finite exclusions and the agreement of the extended lists. The starts vary with time and the large cutoffs need not maximize the ratio. |
| Theorem 6.2 and Proposition 6.3 | Check the ordering of the starts, the reduction to three free indices and the enumeration through length 107. Check that the minimum of a class with weight $A$ is divisible by $4^A$. The class bound assumes a height cutoff. It need not survive selective deletion. |
| Proposition 7.2 | Count the marked left endpoints of consecutive pairs that disagree. Check the boundary at $X$ and the incomplete period at $X-1$. A frequency in a full period does not control marked starts in a short initial segment. |

## Reproduction record

Run in the paper directory with Python 3.9 or later and pdfLaTeX.

```sh
python3 -I -B certify.py
python3 -I -B certify.py --sample 17 67 --height 3
python3 -I -B certify.py --sample 17 67 --height 8 --threshold 17/50
python3 -B -m unittest -q test_preprint
make check
make bundle
```

- The standalone calculation checks 7,315 and 27,405 small integer quadruples, the two rational tail bounds and 131,124 residue prefixes. The maximum first descent time through $2^{20}$ is 183.
- At time 17, cutoff 67, both tests give numerators 17, 13 and 27 for mass, second moment and support, with denominator 27. For $h=3$ the two finite right sides are 110 and 40. For $h=8$ they are $-6$ and $-18$.
- Eight preprint tests passed. They include 444 combinations of time, cutoff, test and height parameter with nonempty marked populations. Direct forward words and ordered pairs check the binary residue calculation. Inverse enumeration checks both translated example lists after 0, 1, 2, 5 and 12 additional odd steps. Direct histories at times 10, 11 and 12 check the bound for neighboring starts across two periods and their partial intervals. The 35 companion tests also passed.
- For Proposition 7.2, the time-17 check gives 79,967 mismatches in the full period of 131,072 possible positions. Through cutoff 67, the lower bound is 8 and the observed count of marked left endpoints with a different neighboring label is 10.
- The source ZIP contained just `preprint.tex` and `anc/certify.py`. After extraction into an empty directory the checker passed and two pdfLaTeX runs produced the same 14-page PDF byte for byte in the local TeX environment. The final log had no unresolved references, undefined citations or overfull boxes.

For a separate build, extract the archive into an empty directory and run the following there.

```sh
python3 -I -B anc/certify.py
pdflatex -no-shell-escape -halt-on-error preprint.tex
pdflatex -no-shell-escape -halt-on-error preprint.tex
```

These checks cover arithmetic and specific examples. They cannot replace an independent reading of the proofs. The manuscript has no Lean formalization. Repository CI checks other work.

## Scope and literature

The preprint contains the definitions and proofs on which it relies. The longer [research companion](main.pdf) retains the twelve-word test, comparisons of signed sums, the treatment of repeated visits, and earlier numbering for the team. Its numerical thresholds apply to its own populations. The preprint focuses on singletons, two heights and the examples. Earlier project records include [the height cutoff](https://research-crafter.com/p/collatz/map?step=N7525) and [the concentration bound](https://research-crafter.com/p/collatz/map?step=N7531).

Section 1.4 distinguishes prior work on equal heights, inverse trees, fixed displacements, balanced coalescence and average behavior. Section 7.1 compares the count with [Said Duran, Corollary C](https://zenodo.org/records/23003524) and [Leen, Theorem A](https://zenodo.org/records/23268751). Their relevant statements concern a complete period of consecutive pairs. The finite comparison in Proposition 7.2 has its own proof. There is no priority claim about synchronization. Confirm the literature comparison before submission.

## Before public submission

- [ ] Obtain a mathematical reading by someone independent of the drafting and code. Record the version reviewed and resolve any objections.
- [ ] Have all authors check the mathematics, references, author order, correspondence address and description of AI assistance. Confirm consent to the final text, submission and license.
- [ ] Rebuild the exact approved source and inspect the submission preview, including the ancillary checker. See the [TeX instructions](https://info.arxiv.org/help/submit_tex.html) and [ancillary file instructions](https://info.arxiv.org/help/ancillary_files.html).
