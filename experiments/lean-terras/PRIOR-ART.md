# Prior art: has Terras (1976) / Everett (1977) been formalized?

Checked 2026-12-14. This is a report only. I built nothing locally. "Sorry-free" means a grep of the proof files found no `sorry`, `admit`, `axiom` or `native_decide` outside comments and statement-only files. For the main candidates the grep covered the whole import closure. Where a repository publishes its own axiom audit, that audit was read too.

**The theorem.** Let T₁ be the shortcut map: T₁(x) = x/2 for even x and (3x+1)/2 for odd x. A number n has a *finite stopping time* if some iterate of T₁ drops below n. Terras proved that the set of such n has natural density 1. He also gave the distribution: the density of {n : σ(n) ≤ k} equals the proportion of length-k parity words with some prefix where 3^m / 2^j < 1.

## Verdict

**It has been formalized, several times and without sorry, in Lean 4 with Mathlib, and once in plain Lean core.**

- None of these is in Mathlib or in google-deepmind/formal-conjectures.
- No formalization exists in the Isabelle AFP or in any Coq project I found.
- The exact distribution theorem (the density of {σ ≤ k}) is formalized too, by visvirial.
- The closest match to this project's `Collatz.TerrasEverett` is visvirial/collatz-conjecture-lean (MIT license). It uses the same standard map and the same range-filter-card form of density, so only a short bridge is needed.

## Hits

| # | Repository (commit checked) | Exact theorem | Sorry-free | License, toolchain |
|---|---|---|---|---|
| 1 | https://github.com/lechmazur/terras_density_one (83c436c, 2026-07-05) | `TerrasDensity.finiteStoppingTime_natDensity_one : HasNatDensity {n : Nat ∣ ∃ k : Nat, accelerated^[k] n < n} 1`, where `accelerated n = if Even n then n / 2 else (3 * n + 1) / 2` and `HasNatDensity s d := Tendsto (fun N => (Nat.count (· ∈ s) N : ℝ) / N) atTop (nhds d)`. Also `card_contracting_words_asymptotic : Tendsto (fun k => (Fintype.card {w : Fin k → Bool // 3 ^ numOdd w < 2 ^ k} : ℝ) / 2 ^ k) atTop (nhds 1)` and `HasNatDensity.of_superset_of_tendsto_one`. | Yes, for the library. `Challenge.lean` has 4 `sorry` on purpose: it is the statement file for the comparator, and `Solution.lean` plus `comparator.json` check that the statements match. | **No license file** (GitHub reports none), so read and cite it but do not copy it. Lean 4.30.0-rc2. Author: Lech Mazur (CCChallenge entry "Terras1976"). |
| 2 | https://github.com/visvirial/collatz-conjecture-lean (c7d1eb3, 2026-12-12) | `Collatz.almost_all_descend (q : ℕ) : ∃ N0, ∀ N ≥ N0, q * ((range N).filter (fun n => ¬ Descends n)).card ≤ N` (Collatz/Terras.lean) and `Collatz.density_not_descends : Tendsto (fun N => (#{n ∈ range N ∣ ¬ Descends n} : ℝ) / N) atTop (nhds 0)` (Collatz/Korec.lean). Here `Descends n := ∃ k, 1 ≤ k ∧ step^[k] n < n` and `step n := if n % 2 = 0 then n / 2 else 3 * n + 1`, which is identical to our `Collatz.T`. **Distribution:** `Collatz.density_stopsBy (k) : Tendsto (fun N => (#{n ∈ range N ∣ ∃ j ∈ Icc 1 k, kstepT^[j] n < n} : ℝ) / N) atTop (nhds (#(goodSet k) / 2 ^ k))`, with `goodSet k := {r ∈ range (2^k) ∣ ∃ j ∈ Icc 1 k, 3 ^ oddCount j r < 2 ^ j}` (Collatz/StoppingTime.lean). Tail bound: `density_tail_le : 1 - #(goodSet k) / 2^k ≤ exp (-((log 2 - binEntropy θ) * k))` with θ = log 2 / log 3 (Collatz/TerrasD.lean). Exact counts: `goodSet_card_ten = 960` and `goodSet_card_hundred`. Also `parity_bijective`, `sum_weight` and `badSet_card`. | Yes. The import closure of TerrasD and Korec (13 modules: Defs, Basic, Descent, Residue, Verify, Main, Cycle, Kernel, Terras, Korec, StoppingTime, StoppingDist, TerrasD) has no sorry, axiom or native_decide. | **MIT**. Lean v4.36.0 (we pin v4.33.1). `Terras.lean` imports `Collatz.Kernel`, which pulls in Cycle, Main and Verify (Verify runs `decide +kernel` up to 2^10). These imports can be cut. |
| 3 | https://github.com/marsgwar/collatz (907d654, 2026-12-08) | `Collatz.Terras.terras_density_theorem : HasNaturalDensity {n : ℕ ∣ HasFiniteStoppingTime n} 1` (Collatz/Terras.lean). It uses the shortcut map `T`, with `HasFiniteStoppingTime n := ∃ k ≥ 1, T^[k] n < n` and `HasNaturalDensity S d := lowerDensity S = d ∧ upperDensity S = d` (liminf and limsup of #(Icc 1 N ∩ S) / N). Collatz/TerrasDistribution.lean adds `drop_density (k) (hk : 1 ≤ k) : HasNaturalDensity {n ∣ T^[k] n < n} (contractingCount k / 2^k)` and `stoppingTime_le_lowerDensity`. That is only a lower bound; the file's docstring says the exact density of {σ ≤ k} is still open there. | Yes. The grep found only "no sorry" doc lines. | **MIT**. Lean v4.36.0. |
| 4 | https://github.com/bohemian-miser/solve-collatz (a57f4f5, 2026-11-30) | `SolveCollatz.terras_natural_density_one (D : Nat) (hD : 0 < D) : ∃ N₀, ∀ N, N₀ ≤ N → exceptionalCount N * D < N`. Here `exceptionalCount N` = #{n < N ∣ ¬ HasFiniteStoppingTime n} and `HasFiniteStoppingTime n := ∃ k, 0 < k ∧ collatzIter k n < n`, on the standard map. Also `terras_natural_density_one_pos`, `terras_bounded_drop_density`, and a pure-Nat Chernoff bound `badCount (5*m) * 108^m ≤ 3125^m` (Collatz/Known/TerrasDensity.lean). | Yes. It uses no Mathlib and has zero sorry, both by repo policy and by grep. | GitHub reports NOASSERTION; the file headers say Apache 2.0. Lean core, no Mathlib. |
| 5 | https://github.com/chessing234/collatz (5907d23) | `Collatz.Papers.Terras1976.terrasDensityOne_proved : terrasDensityOne`, defined as `Collatz.StoppingNaturalDensity.finite_stopping_time_density_one : DensityOne hasFiniteStoppingTime`, where `DensityOne P := ∀ d, 0 < d → ∃ N, ∀ x, N ≤ x → d * badCount P x ≤ x` (accelerated map). | Yes, by grep of the two files. | NOASSERTION. |
| 6 | https://github.com/EvanOman/collatz-lean (e4c139b) | `terras_almost_all_finite_stopping_time {ε : ℝ} (hε : 0 < ε) : ∃ N₀, ∀ N, N₀ ≤ N → (terrasBadCount N : ℝ) < ε * N` and `terras_explicit_power_saving : terrasBadCount N ≤ 3 * N ^ (23/24)` (Collatz/Wave19/TerrasKorecPowerSavingAndEnvelopes.lean). | Yes, by the file header and grep. | No license detected. A very large AI-generated corpus. |
| 7 | https://github.com/IgnatiusPang/collatz-ccchallenge (aead354) | `terras_asymptotic_density_one (N : Nat) (hN : 1 ≤ N) : N * countBelow (nonShrinking8m (4*N)) (2^(32*N)) ≤ 2^(32*N) ∧ ∀ n, 6^(32*N) ≤ n → nonShrinking8m (4*N) (n % 2^(32*N)) = false → ∃ s, 1 ≤ iterCollatz s n ∧ iterCollatz s n < n` (Chamberland1996/CollatzLean/TerrasDensity.lean). This is a quantitative statement about residues, not a density limit. | Yes, by the README's axiom printout and grep. | MIT. |
| 8 | https://github.com/BenFrohman/collatz-terras-density (9bd5cb3) | **Not a proof.** `TerrasDensity.density_from_assumption (h : RemainingLemma) : densityZeroNeverDrops`, where `RemainingLemma := ∀ n, 0 < n → InReverseTree n`; that hypothesis is equivalent to the Collatz conjecture. Also has `tail_le` (a binomial tail) and `terras_inclusion`. | No sorry, but the result is conditional. | Apache-2.0. |
| 9 | https://github.com/Kino1994/collatz-terras-lean (96d13d0) | Only the Terras parity theorem and related facts: `terras_modEq`, `terras_bijective`, `affine_formula` and `coeff_stopping_time_le_stopping_time` (τ ≤ σ). No density theorem. | Yes. | Not checked. |
| 10 | https://github.com/google-deepmind/formal-conjectures (dafc97c, 2026-12-13) | `FormalConjectures/Wikipedia/CollatzConjecture.lean` does **not** state Terras or Everett. It contains `collatz_conjecture` (open, sorry), `collatz_conjecture_of_le_two_pow_71`, `two_pow_71_lt_iterate`, `HasLogTimeDensity`, `exists_pos_hasLogTimeDensity`, `hasLogTimeDensity_163`, `hasLogTimeDensity_116`, `le_period_collatzShortcut`, `IsMCycle`, `not_isMCycle_of_le_91_of_barina`, `not_isMCycle_101` (open) and `no_nontrivial_collatz_cycles` (open). Every research statement ends in `sorry` (10 occurrences). No file in the repository mentions Terras or stopping time. Open PR https://github.com/google-deepmind/formal-conjectures/pull/9204 adds Terras's *coefficient stopping time conjecture*, which is a different statement and still open. | Not applicable (statements only). | Apache-2.0. |
| 11 | https://github.com/google-deepmind/formal-papers, `PaperLib/NumberTheory/Collatz/` (6fbdced) | `StoppingTime.lean` defines the total stopping time `Nat.collatzStoppingTime` and proves the classical map and the shortcut map equivalent. No density theorem. | Yes. | Not checked. |
| 12 | google-research, `collatz_mcycles` | Only m-cycle verifiers; nothing on Terras. | Not applicable. | Not checked. |
| 13 | Mathlib (pinned 0df444a; upstream searched by code and PR search) | No Collatz material anywhere in `Mathlib/` or `Archive/`. | Not applicable. | Not applicable. |
| 14 | Isabelle AFP; cafeinst/CollatzConjecture (Isabelle); noya2012 and ahmed-al-absi (Coq) | No Terras, density or stopping-time result. The AFP uses a Collatz function only as an example of a partial function (`Partial_Function_MR`). | Not applicable. | Not checked. |
| 15 | LeanPool/lean-pool | Kino1994's README cites a `Collatz/Terras.lean` there (parity results). The repository now returns 404, and the forks Vilin97/lean-pool and jtraverso/lean-pool contain no Collatz files. Not verified. | Unknown. | Apache-2.0. |
| 16 | justinalick/collatz-m-cycles-101-lean, tangentproofs/eliahou-collatz-bounds, 0thernes/collatz-conjecture, facebookresearch/atlas-lean | Cycle bounds, the parity bijection (`thm_terras_parity_word_bijection`), or definitions only. No density theorem. | Not applicable. | Not checked. |

Code search also turned up these, which I did not inspect in depth. They are large AI-generated corpora with files named after Terras: moreisee/collatz-conjecture-lean, IgnatiusPang/collatz-lean4-verified (its README credits "mazur-terras"), msharpe248/collatz, FlyerW/Collatz and MettaBlender/collatz-vermutung.

### What the public collatz project already has

- `Collatz/Statements.lean` states `TerrasEverett : Prop := NaturalDensityOne fun n => stoppingTime n < ⊤` but does not prove it. Here:
  - `T` is the **standard** map;
  - `stoppingTime n` is the first `k ≥ 1` with `T^[k] n < n`, as a value in `ℕ∞`;
  - `NaturalDensityOne P := Tendsto (fun N => (#{n ∈ range N | P n} : ℝ) / N) atTop (𝓝 1)`.
- `Collatz/Parity.lean` is proved and has no sorry. It defines `parityVector n k : Fin k → ℕ` and proves:
  - `parityVector_eq_of_modEq (h : n ≡ m [MOD 2 ^ k]) : parityVector n k = parityVector m k`, which is one direction of Terras's parity lemma;
  - `T₁_modEq_of_modEq_pow_succ` and `iterate_T₁_modEq`.
- Still missing for `TerrasEverett`:
  - the affine formula;
  - the odd-count weights;
  - the counting tail bound;
  - residue-class densities;
  - the bridge from `T₁` to `T`.

**The two maps agree on finite stopping time.** Our `stoppingTime` uses the standard map `T`.

- A drop under `T₁` at step k is a drop under `T` at step k plus the number of odd steps.
- Every value on the `T`-orbit that is not on the `T₁`-orbit has the form 3x+1 > x ≥ n, so it can never be a drop.
- So the two "finite stopping time" sets are the same.

Terras's distribution, however, counts `T₁` steps. Stating it for our `stoppingTime` needs a separate `T₁` stopping time, which Statements.lean does not define.

## Fastest route

**Option A: vendor visvirial's proof (about a day).**

1. Port visvirial's Defs, Basic, Terras and Korec (MIT; about 1.4k lines including StoppingTime, StoppingDist and TerrasD) into a `Collatz.Vendor.Visvirial` namespace.
2. Add a notice to THIRD_PARTY_NOTICES.md.
3. Backport from Lean v4.36 to v4.33.1, and cut the `Collatz.Kernel` import.
4. Prove:

```lean
-- step = T by definition, and Descends n ↔ stoppingTime n < ⊤ by unfolding stoppingTime.
theorem terrasEverett : TerrasEverett  -- 1 minus density_not_descends, using card_filter + card_filter_not = N
```

Do not copy lechmazur/terras_density_one: it has no license.

**Option B: our own proof.** Follow the lemma tree below, about 600–900 lines. It takes the same elementary route as visvirial and lechmazur and needs no measure theory.

## Mathlib pieces (pinned rev 0df444a)

Available:
- **Counting:** `Nat.count_eq_card_filter_range`; `Nat.count_modEq_card (v) : b.count (· ≡ v [MOD r]) = b / r + if v % r < b % r then 1 else 0` (Mathlib/Data/Int/CardIntervalMod.lean); `Finset.range_add`, `Finset.sum_range_add` (the additive form of `prod_range_add`), `Finset.card_filter_le`, `Finset.filter_card_add_filter_neg_card_eq_card`.
- **Binomial:** `add_pow`; `Finset.sum_pow_mul_eq_add_pow : ∑ t ∈ s.powerset, a ^ #t * b ^ (#s - #t) = (a + b) ^ #s` and `Fin.sum_pow_mul_eq_add_pow`; `Nat.sum_range_choose`, `Nat.choose_le_two_pow`, `Nat.choose_le_pow_div`, `Nat.four_pow_le_two_mul_add_one_mul_central_binom`; `Real.binEntropy` (Analysis/SpecialFunctions/BinaryEntropy.lean).
- **Limits:** `tendsto_pow_atTop_nhds_zero_of_lt_one`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'` (the squeeze lemma), `Metric.tendsto_atTop`, `WithTop.coe_lt_top`.
- **Probability:** Chernoff bounds `ProbabilityTheory.measure_ge_le_exp_mul_mgf` and `measure_ge_le_exp_cgf` (Probability/Moments/Basic.lean); Hoeffding bounds `ProbabilityTheory.measure_sum_ge_le_of_iIndepFun` and `measure_sum_range_ge_le_of_iIndepFun` (Probability/Moments/SubGaussian.lean); Chebyshev `meas_ge_le_variance_div_sq`; the strong law `ProbabilityTheory.strong_law_ae`; `ProbabilityTheory.binomial` (Distributions/Binomial.lean), `PMF.binomial` and `bernoulliMeasure`.
- **Densities:** only `schnirelmannDensity` (Combinatorics/Schnirelmann.lean) and `NumberField.dirichletDensity`.

Missing:
- **No natural-density API.** There is nothing like `HasDensity`, `natDensity` or an upper density. Upstream PR #42540 ("asymptotic / natural density") was closed without merging on 2026-11-14. We therefore need our own residue-class density lemma and squeeze lemma (L11 and L12).
- **No binomial tail bound in counting form**, i.e. nothing like ∑_{c ≥ θk} C(k,c) ≤ ρ^k 2^k. The measure-theoretic Chernoff and Hoeffding bounds exist. Using them would require a bridge from uniform counting on `range (2^k)` (or on `Fin k → Bool`) to independent Bernoulli coordinates (`iIndepFun`). That bridge costs more than the elementary weight argument in L7–L9.
- **No Collatz material**, such as the affine formula or the parity bijection.

## Lemma tree for `TerrasEverett` (Option B)

The tree uses `Collatz.T`, `Collatz.T₁`, `Collatz.stoppingTime`, `Collatz.NaturalDensityOne` and `Collatz.TerrasEverett` from Statements.lean, and `parityVector_eq_of_modEq` from Parity.lean. It needs one new definition:

```lean
namespace Collatz
open Finset Filter Topology

/-- Number of odd values among the first k iterates T₁^[0] n, ..., T₁^[k-1] n. -/
def oddCount (k n : ℕ) : ℕ := #{i ∈ range k | T₁^[i] n % 2 = 1}
```

Difficulty: S = small, M = medium, L = large.

```
TerrasEverett (L13) ........................................ S
├── L1  stoppingTime_lt_top_iff ............................ S
├── L2  a T₁ drop gives a T drop ........................... M
├── L5  descent on contracting residues .................... S
│   ├── L3  affine formula ................................. M
│   └── L4  T₁^[k] n ≤ 2^k n ............................... S
├── L10 contracting proportion → 1 ......................... S
│   └── L9  bad-residue count (THE HARD STEP: Chernoff) ..... L
│       ├── L7  weight identity Σ a^c b^(k-c) = (a+b)^k ..... M
│       │   └── L6  parity flips between r and r + 2^k ...... M  (uses L3 and Parity.lean)
│       └── L8  arithmetic lower bound on the weight ........ S
├── L11 residue-class density .............................. M
└── L12 squeeze / superset principle ....................... M
```

Leaves, as Lean 4 statement sketches:

```lean
-- L1 (S): unfold stoppingTime; use dif_pos/dif_neg and WithTop.coe_lt_top.
theorem stoppingTime_lt_top_iff (n : ℕ) :
    stoppingTime n < ⊤ ↔ ∃ k, 0 < k ∧ T^[k] n < n

-- L2 (M): every T₁ iterate is a T iterate at a later index, since T (T x) = T₁ x for odd x.
theorem exists_iterate_T_eq_iterate_T₁ (k n : ℕ) : ∃ j, k ≤ j ∧ T^[j] n = T₁^[k] n
theorem stoppingTime_lt_top_of_T₁ {k n : ℕ} (hk : 0 < k) (h : T₁^[k] n < n) :
    stoppingTime n < ⊤

-- L3 (M): Terras's affine formula. Induct on k using
-- oddCount (k+1) n = n % 2 + oddCount k (T₁ n).
theorem iterate_T₁_affine (k r q : ℕ) :
    T₁^[k] (r + 2 ^ k * q) = T₁^[k] r + 3 ^ oddCount k r * q

-- L4 (S): follows from T₁ x ≤ 2 * x.
theorem iterate_T₁_le (k n : ℕ) : T₁^[k] n ≤ 2 ^ k * n

-- L5 (S): write n = r + 2^k * q with r = n % 2^k. Then q ≥ 4^k > T₁^[k] r and (2^k - 3^c) * q ≥ q.
theorem iterate_T₁_lt_of_contracting {k n : ℕ} (hn : 8 ^ k ≤ n)
    (h : 3 ^ oddCount k (n % 2 ^ k) < 2 ^ k) : T₁^[k] n < n

-- L6 (M): r and r + 2^k have the same first k parities (Parity.lean),
-- but L3 with q = 1 adds the odd number 3^c at step k, so the k-th parities differ.
theorem oddCount_add_two_pow (k r : ℕ) : oddCount k (r + 2 ^ k) = oddCount k r
theorem iterate_T₁_add_two_pow_mod_two (k r : ℕ) :
    T₁^[k] (r + 2 ^ k) % 2 ≠ T₁^[k] r % 2

-- L7 (M): induct on k, splitting range (2^(k+1)) into range (2^k) and 2^k + range (2^k)
-- (Finset.sum_range_add). By L6, each pair (r, r + 2^k) contributes a^c * b^(k-c) * (a + b).
theorem sum_weight (a b k : ℕ) :
    ∑ r ∈ range (2 ^ k), a ^ oddCount k r * b ^ (k - oddCount k r) = (a + b) ^ k

-- L8 (S): 49^c ≥ 48^c = 16^c * 3^c ≥ 16^c * 4^j, so (7^c)^2 ≥ (4^c * 2^j)^2.
-- This works because (7/4)^2 = 49/16 > 3.
theorem weight_lower {j c : ℕ} (hc : c ≤ 2 * j) (h : 2 ^ (2 * j) ≤ 3 ^ c) :
    2 ^ j * 4 ^ (2 * j) ≤ 7 ^ c * 4 ^ (2 * j - c)

-- L9 (L), THE HARD PROBABILISTIC STEP. This is a Chernoff (exponential-moment) bound, in counting
-- form, on the number of heads in 2j fair coin flips, at the threshold θ = log 2 / log 3 ≈ 0.631 > 1/2.
-- Proof: restrict L7 (with a = 7 and b = 4, so (a + b)^(2j) = 121^j) to the bad residues,
-- then apply L8 to each term. Result: bad / 2^(2j) ≤ (121/128)^j.
theorem bad_card_le (j : ℕ) :
    #{r ∈ range (2 ^ (2 * j)) | 2 ^ (2 * j) ≤ 3 ^ oddCount (2 * j) r} * (2 ^ j * 4 ^ (2 * j)) ≤ 121 ^ j

-- L10 (S): take the complement of L9, then use tendsto_pow_atTop_nhds_zero_of_lt_one and the squeeze lemma.
theorem contracting_ratio_tendsto :
    Tendsto (fun j => (#{r ∈ range (2 ^ (2 * j)) | 3 ^ oddCount (2 * j) r < 2 ^ (2 * j)} : ℝ)
      / 2 ^ (2 * j)) atTop (𝓝 1)

-- L11 (M): use #R * (N / M) ≤ count ≤ #R * (N / M + 1), or sum Nat.count_modEq_card over R.
theorem tendsto_card_filter_mod_mem {M : ℕ} (hM : 0 < M) (R : Finset ℕ) (hR : R ⊆ range M) :
    Tendsto (fun N => (#{n ∈ range N | n % M ∈ R} : ℝ) / N) atTop (𝓝 ((#R : ℝ) / M))

-- L12 (M): finitely many exceptions cost B / N → 0, every ratio is ≤ 1,
-- and the liminf is ≥ d j for every j, with d j → 1.
theorem naturalDensityOne_of_approx {P : ℕ → Prop} [DecidablePred P]
    (Q : ℕ → ℕ → Prop) [∀ j, DecidablePred (Q j)] (B : ℕ → ℕ) (d : ℕ → ℝ)
    (hsub : ∀ j n, B j ≤ n → Q j n → P n)
    (hQ : ∀ j, Tendsto (fun N => (#{n ∈ range N | Q j n} : ℝ) / N) atTop (𝓝 (d j)))
    (hd : Tendsto d atTop (𝓝 1)) : NaturalDensityOne P

-- L13 (S): take Q j n := 3 ^ oddCount (2j) (n % 2^(2j)) < 2^(2j) and B j := 8^(2j).
-- hsub comes from L5, L2 and L1 (k = 2j > 0 is forced, because 3^0 < 1 is false);
-- hQ comes from L11 and hd from L10.
theorem terrasEverett : TerrasEverett
```

Optional extension: Terras's distribution, stated for `T₁`. This repeats visvirial's `density_stopsBy`.

```lean
-- D1 (S): an iterate lower bound; it shows that 2^j ≤ 3^c rules out a drop at step j.
theorem three_pow_oddCount_mul_le (j n : ℕ) : 3 ^ oddCount j n * n ≤ 2 ^ j * T₁^[j] n
-- D2 (M): beyond 8^k, whether n drops within k steps depends only on n mod 2^k
-- (L5 gives one direction, D1 the other).
theorem stopsBy_iff_of_large {k n : ℕ} (hn : 8 ^ k ≤ n) :
    (∃ j ∈ Icc 1 k, T₁^[j] n < n) ↔ ∃ j ∈ Icc 1 k, 3 ^ oddCount j (n % 2 ^ k) < 2 ^ j
-- D3 (S): L11 plus finitely many exceptions.
theorem density_stopsBy (k : ℕ) :
    Tendsto (fun N => (#{n ∈ range N | ∃ j ∈ Icc 1 k, T₁^[j] n < n} : ℝ) / N) atTop
      (𝓝 ((#{r ∈ range (2 ^ k) | ∃ j ∈ Icc 1 k, 3 ^ oddCount j r < 2 ^ j} : ℝ) / 2 ^ k))
```

**The hard step is L9**, supported by L6–L8. It is a large-deviation bound: among parity words of length k, the proportion with at least θk odd bits (θ = log 2 / log 3) decays exponentially. Everything else is bookkeeping with congruences and epsilons.

The existing proofs bound this proportion in slightly different ways, and none uses Mathlib's measure-theoretic probability:
- the weight trick above (a = 7, b = 4, k = 2j, ratio 121/128) is visvirial's;
- lechmazur uses a mod-5 geometric variant of the same idea;
- bohemian-miser takes k = 5m and proves `badCount (5m) · 108^m ≤ 3125^m`.
