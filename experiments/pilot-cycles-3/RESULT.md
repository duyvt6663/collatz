I froze the public N13 page and checked its arithmetic with independent exact-rational and exact-integer code. The fractions bracket $\log_2 3$, the determinant is $1$, the $M<Q/(3\delta)$ and $44$-transition deficit numbers reproduce, and the final numerical upper bound is below the claimed cutoff. Of the 30 entries in my check table, 28 are marked PASS, 0 FAIL, 1 NOT_CHECKED (the external Hercher/Barina step, which I did not run), and 1 PARTIAL (the final period constant matches, but the external theorem supplying it was not checked). This is a numerical audit only: it does not settle the candidate lemma or the Collatz conjecture.

## Exact numbers and where they came from

The source snapshot is `source/N13.md`, fetched by `python3 fetch_n13.py`; `source/metadata.json` records fetch time `2026-12-13T11:24:05.921991+00:00`, map commit `121aadd059d69bfec9ed7c0fc21c412215d3a929`, and body SHA-256 `9661a87196fff5486df8a5800f26b0089688651086f58ed6fa11fd386eb23b03`.

All arithmetic checks are produced by `python3 audit_n13.py` and written to `out/audit_results.json`, `out/checks.csv`, and `out/audit_stdout.txt`. Logarithms are bounded by exact rational intervals from 70 terms of the positive atanh series plus a geometric tail; floating-point values are used only for display, never for a comparison.

| Claim checked | Exact result | Producing command / file |
|---|---|---|
| $a/b$ and $P/Q$ | $a=1193652440098$, $b=753110839881$, $P=217976794617$, $Q=137528045312$; both fractions are in lowest terms | `audit_n13.py`, checks F1 in `out/checks.csv` |
| $Pb-aQ=1$ | $bP-aQ=1$; explicitly $aQ=164160686868577109720576$ and $bP=164160686868577109720577$ | checks F4/F5 in `out/checks.csv` |
| Bracketing of $\log_2 3$ | $a\ln 2<b\ln 3$ and $Q\ln 3<P\ln 2$ hold using the exact rational bounds. Displayed: $a\ln2_{\rm hi}=827376823422.42770854730874014781756633704814327085 < b\ln3_{\rm lo}=827376823422.42770854730885910868816515488295395500$, and $Q\ln3_{\rm hi}=151090000616.26781376759162344483329054224481042765 < P\ln2_{\rm lo}=151090000616.26781376759252209970415233471521173700$ | checks F2/F3 in `out/checks.csv` |
| Period/rounding constants | $a+P=1411629234715$; $b+Q=890638885193$; $6P=1307860767702<1411629234715<7P=1525837562319$ | checks F6/F7/F8 in `out/checks.csv` |
| Strictly-between factorisation | $K=b(PK-QL)+Q(bL-aK)$; verified symbolically and on 400 constructed integer pairs with both gaps positive | checks F9/F10 in `out/checks.csv` |
| $\delta=P\ln2-Q\ln3$ | $8.9865487086179247040130935153700871655574981095288\times10^{-13} \le \delta \le 8.9865487086179247040224241568275828934345144912858\times10^{-13}$ | check D1 in `out/checks.csv` |
| $M<Q/(3\delta)<44247\cdot2^{60}$ | The substitution $D=t\delta$, $K=tQ$ gives $M<Q/(3\delta)$ exactly; the numerical bound is $Q/(3\delta)\le 51012555828807148352152.4135675187042814712008232701797451954 < 44247\cdot2^{60}=51013317814339158147072$ | checks D2/D3 in `out/checks.csv` |
| Auxiliary inequalities | $4DQ<10$ since $24\delta_{\rm upper}Q=2.96616594719352248061648033145<10$; $12\delta_{\rm upper}=1.07838584503415096448269089882\times10^{-11}<1$ | checks D4/D5 in `out/checks.csv` |
| 44-transition deficit | $565835263630$, from 45 phase intervals, by both a forward DP and an independent backward value-propagation DP; the per-interval totals agree | `python3 audit_n13.py`; `python3 repro_transition_counts.py`; `out/transition_counts.txt` |
| Five-transition reproduction note | 45 intervals, 1298 five-transition height sequences before merging, 1166 distinct $(H,\text{cost})$ DP states; maximum total exponent $=8$, maximum single exponent $=4$ | `python3 repro_transition_counts.py`, output in `out/transition_counts.txt`; checks in `python3 -m unittest -v test_transition_count.py`, log in `out/transition_validation.txt` |
| Counting arithmetic | $280+16\cdot44=984$; if $u_i\ge1/4$ then $280u_i=70$ | checks T2/T2b in `out/checks.csv` |
| $U>0.06695$ | Using the reproduced deficit and $K\ge Q$: $U\ge(70-565835263630/Q)/984=0.06695698539495014688121042347899560511251>0.06695$ | check T3 in `out/checks.csv` |
| Final bound | $33382490046638006961186.09328484028754106709241151181597168047374428995 < 28955\cdot2^{60}=33382842165891254190080$; the ratio of the computed upper bound to the cutoff is $0.9999894520888455985058606598945280020767$ | check T4 in `out/checks.csv` |
| Section 4 fractions | $c/d=103768467013/65470613321$, $e/f=114208327604/72057431991$; both bracket $\log_2 3$; $de-cf=1$; $c+e=P=217976794617$, $d+f=Q=137528045312$ | checks S1/S2/S3 in `out/checks.csv` |
| Section 4 second multiple | $2f=144114863982>Q=137528045312$, so below the denominator sum there is no second multiple of the upper ratio | check S3b in `out/checks.csv` |
| Section 4 crude log bound | $e\ln2-f\ln3\le5.510890095769572657224138652492305956676\times10^{-12}<f/(3\cdot2^{71})=1.017250316515217281078398148252972532646\times10^{-11}$ | check S4 in `out/checks.csv` |
| Verification-bound containment | $3\cdot2^{69}=1770887431076116955136\le2075\cdot2^{60}=2392312122059207475200$, and $2^{71}=2361183241434822606848\le2075\cdot2^{60}$ | check S5 in `out/checks.csv` |

The status totals are exactly: PASS = 28, FAIL = 0, NOT_CHECKED = 1, PARTIAL = 1. They can be regenerated with `python3 audit_n13.py`; the machine-readable status list is `out/audit_results.json` and `out/checks.csv`.

## Dead ends

- Directly enumerating all 44-transition paths is not practical: the forward multiplicity with accumulated cost below 70 is 61,132,963,447 paths (`out/transition_counts.txt`). I used two exact DPs for the full count and used direct enumeration only on the five-transition test case.
- Sampling a few arbitrary fraction pairs to test the “strictly between” identity was uninformative, because the Farey denominators are in the hundreds of billions and ordinary small samples do not lie between the two fractions. I replaced that with a symbolic coefficient check plus a 400-pair constructed family; this is why the final test is not a random sample.
- I could not rerun Hercher's Corollary 29 or Barina's distributed search; no local implementation or data set for those external results is in this checkout. They are marked NOT_CHECKED / not run, not inferred from the numerical containment checks.

## Caveats

- This audit does not establish the candidate lemma, any cycle-exclusion theorem, or the Collatz conjecture. I checked arithmetic consequences and finite counts, not the analytic derivations of the phase grid, the Riemann-sum mean bound, or the global counting coverage.
- The final estimate and $U>0.06695$ checks are conditional on the inequalities exactly as stated in N13 (for example $70K\le984KU+565835263630$ and $K\ge Q$). The arithmetic substitution passes; I did not independently derive those inequalities.
- The 44-transition reproduction follows my reading of the prose in N13. The forward/backward agreement and the five-transition direct-enumeration test are consistency checks on that implementation, not a formal verification of the prose-to-code translation.
- The final bound has a small relative margin of about $1.05\times10^{-5}$; a change in the stated inequality directions or constants could remove it. Exact rational intervals were used, but the result is only as good as the candidate's unverified analytic steps.
- The page is a snapshot from the fetch time above. I did not check later edits to the public map.
