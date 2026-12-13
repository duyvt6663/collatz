# pilot-2adic-4: Bernstein--Lagarias conjugacy Phi modulo 2^64

I implemented the Bernstein--Lagarias 3x+1 conjugacy map Phi on 2-adic integers and computed it at 64-bit precision for every integer from 0 through 65,535. In plain terms, the parity of each computed value matched the parity of its input, every two independently written versions of the map agreed, and the map behaved as expected when the lowest binary digit was removed and fed through the shortcut Collatz step. The same inverse-limit ("solenoidal") compatibility held at every precision from 2^1 through 2^64, and exhaustive permutation checks through 2^20 matched the known order pattern. These are finite checks only: they do not settle the Collatz conjecture or say anything about all positive integers.

## Definition and convention used

Write a 2-adic integer as

```
x = sum_{j >= 0} 2^{d_j},     d_0 < d_1 < ...
```

and define

```
Phi(x) = - sum_{j >= 0} 3^{-(j+1)} 2^{d_j}.
```

All arithmetic is in Z_2; `3^{-1}` means the inverse of 3 modulo the chosen power of 2. Modulo 2^k, only set bits d_j < k can contribute, so the truncation is exact. The implementation is `experiments/pilot-2adic-4/phi.py`.

I used the shortcut Collatz map `T(y)=y/2` for even y and `T(y)=(3y+1)/2` for odd y, and the one-sided binary shift `S(n)=floor(n/2)` that drops the least significant bit. The checked commuting relation is `T(Phi(n)) = Phi(S(n))`.

## Exact checks and numbers

Main command, run from `experiments/pilot-2adic-4/`:

```
python3 phi.py --n-max 65536 --k 64 --perm-max-k 20 --outdir out
```

It wrote `out/phi_results.json`, `out/phi_n_mod2_64.tsv`, and `out/phi_run.log`.
The member-facing copies are in `out/pilot-2adic-4/`.

| What was checked | Exact result | Produced by / file |
|---|---:|---|
| Values Phi(n) mod 2^64 for n < 2^16 | 65,536 data rows plus header; 2.3 MB | `out/phi_n_mod2_64.tsv` |
| SHA-256 of the data table | `9a519fcd2f4d68f64bc0f9b3e62b9e6eebd17aa9a23672c59ebd2f18160f3d95` | `out/SHA256SUMS` |
| SHA-256 of the JSON result file | `7a9420077675d1fec822dd65e923becef952b5bb5bce35d3f69dc5868c5c25dd` | `out/SHA256SUMS` |
| Independent implementations agree at k=64 | 65,536 tested, 0 mismatches | `phi_results.json`, key `implementation_crosscheck` |
| Distinct residues Phi(n) mod 2^64 for n < 2^16 | 65,536 distinct out of 65,536 | direct recount from `phi_table(65536,64)` in `phi.py` |
| n even and Phi(n) even | 32,768 | `phi_results.json`, key `parity` |
| n even and Phi(n) odd | 0 | same |
| n odd and Phi(n) even | 0 | same |
| n odd and Phi(n) odd | 32,768 | same |
| Parity mismatches Phi(n) mod 2 vs n mod 2 | 0 | same |
| Adjacent truncation compatibility, k=1..64 and n < 2^16 | 63 x 65,536 = 4,128,768 comparisons, 0 violations | `phi_results.json`, key `truncation_compatibility` |
| Multiplied shift identity, k=1..64 and n < 2^16 | 64 x 65,536 = 4,194,304 checks, 0 violations | `phi_results.json`, key `shift_checks` |
| Direct T(Phi(n)) = Phi(floor(n/2)) at k=64 | 65,536 tested, 0 violations; used a 65-bit auxiliary Phi before dividing by 2 | `phi_results.json`, key `direct_shift_conjugacy` |
| Known fixed points Phi(-1)=-1, Phi(1/3)=1/3, Phi(1)=-1/3, Phi(-1/3)=1 | 4 values x 64 precisions = 256 checks, 0 failures | `phi_results.json`, key `fixed_point_checks` |
| Exhaustive permutation checks Phi mod 2^k for k=1..20 | 1+2+...+2^20 = 2,097,150 residues, all permutations | `phi_results.json`, key `permutation_checks` |
| Order of Phi mod 2^k for k=6..20 | exactly 2^(k-4) at every k=6,...,20; at k=20 the order is 65,536 | same |
| Number of cycles at k=20 | 9,775 | same |

The parity result is also immediate from the formula: modulo 2, only the term with set bit d_0=0 survives, so an odd n gives Phi(n) = -1/3 = 1 (mod 2), while an even n has no d=0 term and gives Phi(n) = 0 (mod 2).

Exact 64-bit residues for the first few inputs, from `out/phi_n_mod2_64.tsv`:

| n | Phi(n) mod 2^64 |
|---:|---:|
| 0 | `0x0000000000000000` |
| 1 | `0x5555555555555555` |
| 2 | `0xaaaaaaaaaaaaaaaa` |
| 3 | `0x38e38e38e38e38e3` |
| 4 | `0x5555555555555554` |
| 5 | `0x1c71c71c71c71c71` |

At k=64 the four fixed-point/cycle checks read:

```
Phi(-1)   mod 2^64 = 0xffffffffffffffff
Phi(1/3)  mod 2^64 = 0xaaaaaaaaaaaaaaab
Phi(1)    mod 2^64 = 0x5555555555555555
Phi(-1/3) mod 2^64 = 0x0000000000000001
```

All are reproduced in `out/phi_results.json` under `fixed_point_checks` and by the command above.

## Dead ends

1. **Naive precision-by-precision recomputation timed out.** My first implementation recomputed the weighted set-bit sum for every n at every k. The full command exceeded the 30-second command limit, so I replaced it with an O(n) table recurrence for x=2u and x=2u+1 while keeping the set-bit sum as an independent cross-check. The first timed-out invocation produced no scientific result.
2. **A direct shift check had a precision bug.** The first version of the direct check truncated a 65-bit Phi value to 64 bits before dividing by 2 on the odd branch. In a 4,096-value smoke test this produced 2,040 false violations (first at n=1). The issue was that the quotient needs the extra bit; after keeping the 65-bit representative until after division, the smoke test and the full 65,536-value run both had 0 violations.
3. **Primary paper URLs were not reachable.** Fetches of the AMS, Cambridge, and arXiv pages via the sandbox proxy returned HTTP 403. I therefore used the formula and stated fixed-point/order facts recorded in this repository's `research/logic/related_work.md` entries RW53 and RW54, and tested those statements computationally. I did not read the primary Bernstein or Bernstein--Lagarias papers in this session.
4. **A simpler parity-sequence sum was not the Bernstein--Lagarias Phi.** I considered the obvious map sending a parity sequence back to the binary integer with the same bits, but it does not match the repository's stated fixed points or the weighted formula. I discarded it rather than use it as a substitute.
5. **Permutation/order checks above k=20 were not run.** Exhaustive enumeration at k=64 means 2^64 residues and was not attempted. No claim is made beyond the tested range.

## Caveats

- Everything here is a finite computation over n < 2^16 and precisions k <= 64. It does not establish the Collatz conjecture, an all-n statement, a density statement, or anything about divergent orbits.
- The reported Phi values are residues modulo 2^64, not ordinary integers. They are exact 2-adic truncations, but a hexadecimal residue does not determine a real number or a positive-integer statement.
- The formula and the `T(Phi(n)) = Phi(floor(n/2))` convention follow the repository's source summary. The primary sources were not downloaded or independently transcribed here; a different paper convention for the shift could require relabelling the commuting relation.
- The direct k=64 shift check used an auxiliary 65-bit Phi before dividing by 2. All values in the required data table are 64-bit values.
- The exhaustive inverse-limit compatibility check tested adjacent reductions for all n < 2^16 and k=1..64, not every 2-adic integer.
- The permutation order pattern was verified only through k=20. The paper's larger computational claims (for example, statements about odd fixed points at larger n) were not run or re-checked.
