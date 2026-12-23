import Collatz.MCycles.ManyThirteen
import Collatz.MCycles.FastEval
import Collatz.ResidueSieve

/-!
# Cycle exclusion certificates: Hercher 2023 (`m ≤ 91`) and modular `RiseCap` hook (`m ≤ 111`)

Combines:
1. `ManyRise.oddCap` (from Rhin's 1987 linear form in two logarithms + Hanson's
   `lcm(1..n) ≤ 3^n`, formalized unconditionally in `Erdos1135` and `Collatz.MCycles`),
2. Unimodular Farey lower bounds on `P * log 2 - K * log 3` (`LogBounds.lean`),
3. Cyclic valley decomposition and run-grouped cycle log bounds (`Valleys.lean`),
4. Single-rise height growth and optional `RiseCap` multi-rise capacity DP (`Capacity.lean`),
5. Rank-cut arc-splitting valley reciprocal bounds (`RankCut.lean`),

to prove:
- `noMCyclesUpTo_of_verifiedBelow`: reusable single-floor exclusion theorem
  deriving `NoMCyclesUpTo M` from `VerifiedBelow B` and a Farey cover of `[1, oddCap M)`
  (instantiated for `M = 17` from `VerifiedBelow (2 ^ 23)` and `M = 26` from
  `VerifiedBelow (2 ^ 29)`).
- `noMCyclesUpTo_of_verified_2pow71_caps`: modular rank-cut theorem excluding all
  `m`-cycles (`m ≤ M`) from `VerifiedBelow (2 ^ 71)` and any validated `caps : List RiseCap`.
- `noMCyclesUpTo_91_of_verified_2pow71` and `noMCyclesUpTo_91_of_verified_2075`:
  Hercher's 2023 theorem (`m ≤ 91`) proved in pure Lean with **zero search tables**
  (`caps = []`), checked in the kernel via `decide +kernel`.
- `noMCyclesUpTo_111_of_shortCaps`: ready-to-plug hook for Claim C07 (`m ≤ 111`)
  from the 17-entry `shortCaps` list (`short.txt`).
-/

namespace Collatz
namespace MCycles

set_option exponentiation.threshold 500

/-- Helper: `VerifiedBelow` is downward monotone in the verification threshold. -/
lemma verifiedBelow_mono {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂) (hV : VerifiedBelow B₂) :
    VerifiedBelow B₁ :=
  fun n hn hlt => hV n hn (lt_of_lt_of_le hlt hle)

/-- Check that `rows` consists of valid `FareyRow`s contiguously covering `[cur, target]`. -/
def rowsCoverFrom (cur target : ℕ) : List FareyRow → Bool
  | [] => decide (target < cur)
  | row :: rest =>
    row.valid && decide (row.a ≤ cur) && rowsCoverFrom (row.b + 1) target rest

lemma rowsCoverFrom_mem {cur target K : ℕ} {rows : List FareyRow}
    (hcov : rowsCoverFrom cur target rows = true)
    (hlo : cur ≤ K) (hhi : K ≤ target) :
    ∃ row ∈ rows, row.valid = true ∧ row.a ≤ K ∧ K ≤ row.b := by
  induction rows generalizing cur with
  | nil =>
    simp only [rowsCoverFrom, decide_eq_true_eq] at hcov
    omega
  | cons row rest ih =>
    simp only [rowsCoverFrom, Bool.and_eq_true, decide_eq_true_eq] at hcov
    obtain ⟨⟨hv, ha⟩, hrest⟩ := hcov
    by_cases hKb : K ≤ row.b
    · exact ⟨row, List.mem_cons.mpr (Or.inl rfl), hv, le_trans ha hlo, hKb⟩
    · obtain ⟨r', hr'mem, hr'v, hr'a, hr'b⟩ := ih hrest (by omega)
      exact ⟨r', List.mem_cons.mpr (Or.inr hr'mem), hr'v, hr'a, hr'b⟩

/-! ## Deliverable 1: Reusable `noMCyclesUpTo_of_verifiedBelow` -/

/-- Certified lower bound on the least cycle minimum `m` across `K ∈ [a, b]`
from `VerifiedBelow B` and `ManyRise.Constraints` (`36000 ≤ m`, `2^(K / H M) ≤ m + 1`). -/
def verifiedMinLo (M B a : ℕ) : ℕ :=
  max (max B 36000) (2 ^ min 400 (a / ManyRise.H M) - 1)

/-- Check `M ≤ verifiedMinLo M B row.a * row.lowerQ` on every `row ∈ rows`. -/
def checkRowsVerifiedBelow (M B : ℕ) : List FareyRow → Bool
  | [] => true
  | row :: rest =>
    decide ((M : ℚ) ≤ (verifiedMinLo M B row.a : ℚ) * row.lowerQ) &&
      checkRowsVerifiedBelow M B rest

private lemma checkRowsVerifiedBelow_mem {M B : ℕ} {rows : List FareyRow}
    (h : checkRowsVerifiedBelow M B rows = true) {row : FareyRow} (hmem : row ∈ rows) :
    (M : ℚ) ≤ (verifiedMinLo M B row.a : ℚ) * row.lowerQ := by
  induction rows with
  | nil => cases hmem
  | cons r rs ih =>
    simp only [checkRowsVerifiedBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hmem with rfl | hrs
    · exact h.1
    · exact ih h.2 hrs

/-- Kernel-checkable certificate excluding `m`-cycles (`m ≤ M`) from `VerifiedBelow B`
using `ManyRise.oddCap M` and a contiguous Farey table `rows`. -/
def checkVerifiedBelow (M B : ℕ) (rows : List FareyRow) : Bool :=
  decide (1 ≤ ManyRise.oddCap M) &&
    rowsCoverFrom 1 (ManyRise.oddCap M - 1) rows &&
    checkRowsVerifiedBelow M B rows

/-- **Reusable `VerifiedBelow B → NoMCyclesUpTo M` theorem**: combines the
unconditional Rhin ceiling `K < ManyRise.oddCap M` with any kernel-checked Farey
cover `rows` and orbit verification threshold `B`. -/
theorem noMCyclesUpTo_of_verifiedBelow (M B : ℕ) (rows : List FareyRow)
    (hcheck : checkVerifiedBelow M B rows = true)
    (hV : VerifiedBelow B) :
    NoMCyclesUpTo M := by
  simp only [checkVerifiedBelow, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hcap1, hcov⟩, hrows⟩ := hcheck
  intro t htM x hx hc
  obtain ⟨i, K, D, b, _, hper, _, _⟩ := ManyRise.cycle_bounds hx hc
  set m := T₁^[i] x
  have ht0 : 0 < t := b.positive
  have hK1 : 1 ≤ K := le_trans ht0 b.rises
  have hD0 : 0 < D := lt_of_lt_of_le ht0 (le_trans (Nat.le_add_left t K) b.falls)
  have hKcap : K < ManyRise.oddCap M := lt_of_lt_of_le b.odd (ManyRise.cap_mono htM)
  obtain ⟨row, hmem, hv, haK, hKb⟩ := rowsCoverFrom_mem hcov hK1 (by omega)
  have hrowQ : (M : ℚ) ≤ (verifiedMinLo M B row.a : ℚ) * row.lowerQ :=
    checkRowsVerifiedBelow_mem hrows hmem
  have hBm : B ≤ m := Collatz.Cycles.cycle_elem_ge_of_verified hV hx hD0 hper i
  have hexp_le : min 400 (row.a / ManyRise.H M) ≤ K / ManyRise.H t := by
    calc min 400 (row.a / ManyRise.H M)
        ≤ row.a / ManyRise.H M := Nat.min_le_right _ _
      _ ≤ K / ManyRise.H M := Nat.div_le_div_right haK
      _ ≤ K / ManyRise.H t :=
          Nat.div_le_div_left (ManyRise.H_mono htM) (ManyRise.H_pos ht0)
  have hpow_m : 2 ^ min 400 (row.a / ManyRise.H M) - 1 ≤ m := by
    have h1 : 2 ^ min 400 (row.a / ManyRise.H M) ≤ m + 1 :=
      (Nat.pow_le_pow_right (by decide) hexp_le).trans b.size
    omega
  have hmLo_le : verifiedMinLo M B row.a ≤ m := by
    unfold verifiedMinLo
    exact max_le (max_le hBm b.large) hpow_m
  have hmLo_pos : 0 < verifiedMinLo M B row.a := by
    unfold verifiedMinLo
    have : 36000 ≤ max (max B 36000) (2 ^ min 400 (row.a / ManyRise.H M) - 1) :=
      le_trans (le_max_right B 36000) (le_max_left _ _)
    omega
  have hlow : ((row.lowerQ : ℚ) : ℝ) < (D : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 :=
    FareyRow.lower_lt hv haK hKb b.logpos
  have hmLo_posR : (0 : ℝ) < (verifiedMinLo M B row.a : ℝ) := by exact_mod_cast hmLo_pos
  have hdiv_le : (t : ℝ) / (m : ℝ) ≤ (M : ℝ) / (verifiedMinLo M B row.a : ℝ) :=
    div_le_div₀ (Nat.cast_nonneg M) (by exact_mod_cast htM) hmLo_posR (by exact_mod_cast hmLo_le)
  have hrowR : (M : ℝ) ≤ (verifiedMinLo M B row.a : ℝ) * ((row.lowerQ : ℚ) : ℝ) := by
    have hq : ((M : ℚ) : ℝ) ≤ (((verifiedMinLo M B row.a : ℚ) * row.lowerQ : ℚ) : ℝ) := by
      exact_mod_cast hrowQ
    push_cast at hq
    exact hq
  have hcapR : (M : ℝ) / (verifiedMinLo M B row.a : ℝ) ≤ ((row.lowerQ : ℚ) : ℝ) :=
    (div_le_iff₀ hmLo_posR).mpr (by linarith)
  linarith [b.logupper]

/-- Two-row Farey cover of `[1, ManyRise.oddCap 17 - 1]` (`oddCap 17 = 6240911`). -/
def fareyRows17 : List FareyRow :=
  [ { a := 1, b := 190536, p := 176251, q := 111202, r := 125743, s := 79335 },
    { a := 190537, b := 6240910, p := 9840059, q := 6208386, r := 301994, s := 190537 } ]

/-- Three-row Farey cover of `[1, ManyRise.oddCap 26 - 1]` (`oddCap 26 = 434250722`). -/
def fareyRows26 : List FareyRow :=
  [ { a := 1, b := 10590736, p := 16483927, q := 10400200, r := 301994, s := 190537 },
    { a := 10590737, b := 397573378, p := 357638239, q := 225644606, r := 272500658, s := 171928773 },
    { a := 397573379, b := 434250721, p := 357638239, q := 225644606, r := 630138897, s := 397573379 } ]

theorem noMCyclesUpTo_17_of_verifiedBelow (hV : VerifiedBelow (2 ^ 23)) :
    NoMCyclesUpTo 17 :=
  noMCyclesUpTo_of_verifiedBelow 17 4638826 fareyRows17 (by decide +kernel)
    (verifiedBelow_mono (by decide) hV)

theorem noMCyclesUpTo_26_of_verifiedBelow (hV : VerifiedBelow (2 ^ 29)) :
    NoMCyclesUpTo 26 :=
  noMCyclesUpTo_of_verifiedBelow 26 403053892 fareyRows26 (by decide +kernel)
    (verifiedBelow_mono (by decide) hV)

/-! ## Deliverable 2: Hercher 2023 (`m ≤ 91`, zero tables) and modular `RiseCap` hook (`m ≤ 111`) -/

/-- Six unimodular Farey intervals covering `K ∈ [1, 10^32 - 1]` from `certificate.py`. -/
def fareyRows : List FareyRow :=
  [ { a := 1
      b := 4640282259296926455
      p := 6724555128221608268
      q := 4242721909926539673
      r := 630118245525664765
      s := 397560349370386783 },
    { a := 4640282259296926456
      b := 27444133206411171952
      p := 36143248623210700400
      q := 22803850947114245497
      r := 7354673373747273033
      s := 4640282259296926456 },
    { a := 27444133206411171953
      b := 77692117359936589402
      p := 79641170620168673833
      q := 50247984153525417450
      r := 43497921996957973433
      s := 27444133206411171953 },
    { a := 77692117359936589403
      b := 205632218873398596255
      p := 202780263237295321099
      q := 127940101513462006853
      r := 123139092617126647266
      s := 77692117359936589403 },
    { a := 205632218873398596256
      b := 7941964418702608664580
      p := 12261796429850908150604
      q := 7736332199829210068325
      r := 325919355854421968365
      s := 205632218873398596256 },
    { a := 7941964418702608664581
      b := 10 ^ 32 - 1
      p := 115262563797384656113699516516573
      q := 72722580972698292428980549124384
      r := 55903041915705101922536695520222
      s := 35270892459770675836042178475339 } ]

/-- Kernel-checkable grouped rank-cut certificate across `[1, 10^32)` up to `M`,
evaluated in linear single-pass form via `fastRowRankNums`. -/
def checkAllRanges (M : ℕ) (caps : List RiseCap) : Bool :=
  decide (ManyRise.oddCap M ≤ 10 ^ 32) &&
    rowsCoverFrom 1 (10 ^ 32 - 1) fareyRows &&
    checkFastPairs (fastRowRankNums caps M fareyRows)

/-- **Modular grouped `m`-cycle exclusion theorem**: given `VerifiedBelow (2 ^ 71)`
and any list `caps : List RiseCap` of validated multi-rise caps, if
`checkAllRanges M caps = true`, then `NoMCyclesUpTo M`. -/
theorem noMCyclesUpTo_of_verified_2pow71_caps (M : ℕ) (caps : List RiseCap)
    (hvalid : ∀ c ∈ caps, c.Valid)
    (hcert : checkAllRanges M caps = true)
    (hV : VerifiedBelow (2 ^ 71)) :
    NoMCyclesUpTo M := by
  simp only [checkAllRanges, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨hcap, hcov⟩, hrows⟩ := hcert
  intro t htM x hx hc
  let cv := extractCycleValleys hc
  have hK1 : 1 ≤ cv.K := cv.K_pos
  have hK_lt : cv.K < 10 ^ 32 :=
    lt_of_lt_of_le (lt_of_lt_of_le (cv.constraints hx).odd (ManyRise.cap_mono htM)) hcap
  obtain ⟨row, hmem, hv, haK, hKb⟩ := rowsCoverFrom_mem hcov hK1 (by omega)
  have hpair_mem : (row, rankUpperNum (precomputeBounds caps M) M row.a) ∈
      fastRowRankNums caps M fareyRows := by
    rw [fastRowRankNums_eq]
    exact List.mem_map.mpr ⟨row, hmem, rfl⟩
  have hq : rankUpperQ (precomputeBounds caps M) M row.a ≤ row.lowerQ :=
    checkFastPairs_mem hrows hpair_mem
  have hqR : ((rankUpperQ (precomputeBounds caps M) M row.a : ℚ) : ℝ) ≤
      ((row.lowerQ : ℚ) : ℝ) := by exact_mod_cast hq
  obtain ⟨hlog_pos, hlog_lt⟩ := cv.log_bounds
  have hlow : ((row.lowerQ : ℚ) : ℝ) < (cv.p : ℝ) * Real.log 2 - (cv.K : ℝ) * Real.log 3 :=
    FareyRow.lower_lt hv haK hKb hlog_pos
  have hup : ∑ i : Fin t, 1 / (cv.v i : ℝ) ≤
      ((rankUpperQ (precomputeBounds caps M) M row.a : ℚ) : ℝ) :=
    rankUpperQ_ge_valley_sum hvalid cv hV hx htM haK
  linarith

/-- **Hercher 2023 (`m ≤ 91`)** from `VerifiedBelow (2 ^ 71)` with **zero search tables**
(`caps = []`), checked purely in the Lean kernel. -/
theorem noMCyclesUpTo_91_of_verified_2pow71
    (hV : VerifiedBelow (2 ^ 71)) :
    NoMCyclesUpTo 91 :=
  noMCyclesUpTo_of_verified_2pow71_caps 91 [] (by intro _ h; cases h) (by decide +kernel) hV

/-- **Hercher 2023 (`m ≤ 91`)** under Barina's `2075 * 2 ^ 60` verification threshold
(`2 ^ 71 = 2048 * 2 ^ 60 ≤ 2075 * 2 ^ 60`). -/
theorem noMCyclesUpTo_91_of_verified_2075
    (hV : VerifiedBelow (2075 * 2 ^ 60)) :
    NoMCyclesUpTo 91 :=
  noMCyclesUpTo_91_of_verified_2pow71 (verifiedBelow_mono (by decide) hV)

/-- The 17 unconditional 2-rise and 3-rise caps from `short.txt` sufficient for `M = 111`. -/
def shortCaps : List RiseCap :=
  [ ⟨2, 123, 128⟩,
    ⟨2, 835, 842⟩,
    ⟨2, 1344, 1352⟩,
    ⟨2, 2164, 2174⟩,
    ⟨2, 3485, 3494⟩,
    ⟨2, 5613, 5626⟩,
    ⟨2, 9040, 9054⟩,
    ⟨2, 14558, 14573⟩,
    ⟨2, 23446, 23458⟩,
    ⟨2, 37763, 37775⟩,
    ⟨2, 60821, 60836⟩,
    ⟨2, 97951, 97965⟩,
    ⟨2, 151960, 151978⟩,
    ⟨3, 79, 88⟩,
    ⟨3, 203, 216⟩,
    ⟨3, 325, 340⟩,
    ⟨3, 522, 539⟩ ]

/-- **Claim C07 hook (`m ≤ 111`)**: once the 17 entries of `shortCaps` are certified
(`∀ c ∈ shortCaps, c.Valid`), `NoMCyclesUpTo 111` follows immediately from
`VerifiedBelow (2 ^ 71)`. -/
theorem noMCyclesUpTo_111_of_shortCaps
    (hvalid : ∀ c ∈ shortCaps, c.Valid)
    (hV : VerifiedBelow (2 ^ 71)) :
    NoMCyclesUpTo 111 :=
  noMCyclesUpTo_of_verified_2pow71_caps 111 shortCaps hvalid (by decide +kernel) hV

/-! ## Phase 2: Parameterized rank-cut certificates (`m ≤ 18` unconditional, `m ≤ 37`, `m ≤ 133`) -/

/-- Parameterized grouped rank-cut certificate across `[1, ceilK)` up to `M` starting at
floor `2 ^ H0` with outward leg slack `eps / 10^18` and height list `grid`. -/
def checkAllRangesGen (H0 eps ceilK M : ℕ) (grid : List ℕ) (rows : List FareyRow)
    (caps : List RiseCap) : Bool :=
  decide (1 ≤ ceilK) &&
    decide (ManyRise.oddCap M ≤ ceilK) &&
    rowsCoverFrom 1 (ceilK - 1) rows &&
    checkFastPairs (fastRowRankNumsGen H0 eps grid caps M rows)

/-- **Parameterized grouped `m`-cycle exclusion theorem**: given `(H0 eps ceilK M : ℕ)`,
`grid : List ℕ` (`∀ H ∈ grid, H ≤ 220`), `VerifiedBelow (2 ^ H0)`, leg slack
`log₂(1 + (2/3) / 2^H0) ≤ eps / 10^18`, and valid `caps : List RiseCap`, if
`checkAllRangesGen H0 eps ceilK M grid rows caps = true`, then `NoMCyclesUpTo M`. -/
theorem noMCyclesUpTo_of_verified_gen (H0 eps ceilK M : ℕ) (grid : List ℕ)
    (rows : List FareyRow) (caps : List RiseCap)
    (hgrid : ∀ H ∈ grid, H ≤ 220)
    (hver : VerifiedBelow (2 ^ H0))
    (hslack : Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2 ≤ (eps : ℝ) / 10 ^ 18)
    (hvalid : ∀ c ∈ caps, c.Valid)
    (hcert : checkAllRangesGen H0 eps ceilK M grid rows caps = true) :
    NoMCyclesUpTo M := by
  simp only [checkAllRangesGen, Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨⟨⟨hceil1, hcap⟩, hcov⟩, hrows⟩ := hcert
  intro t htM x hx hc
  let cv := extractCycleValleys hc
  have hK1 : 1 ≤ cv.K := cv.K_pos
  have hK_lt : cv.K < ceilK :=
    lt_of_lt_of_le (lt_of_lt_of_le (cv.constraints hx).odd (ManyRise.cap_mono htM)) hcap
  obtain ⟨row, hmem, hv, haK, hKb⟩ := rowsCoverFrom_mem hcov hK1 (by omega)
  have hpair_mem : (row, rankUpperNumGen H0 (precomputeBoundsGen eps grid caps M) M row.a) ∈
      fastRowRankNumsGen H0 eps grid caps M rows := by
    rw [fastRowRankNumsGen_eq]
    exact List.mem_map.mpr ⟨row, hmem, rfl⟩
  have hq : rankUpperQGen H0 (precomputeBoundsGen eps grid caps M) M row.a ≤ row.lowerQ :=
    checkFastPairs_mem hrows hpair_mem
  have hqR : ((rankUpperQGen H0 (precomputeBoundsGen eps grid caps M) M row.a : ℚ) : ℝ) ≤
      ((row.lowerQ : ℚ) : ℝ) := by exact_mod_cast hq
  obtain ⟨hlog_pos, hlog_lt⟩ := cv.log_bounds
  have hlow : ((row.lowerQ : ℚ) : ℝ) < (cv.p : ℝ) * Real.log 2 - (cv.K : ℝ) * Real.log 3 :=
    FareyRow.lower_lt hv haK hKb hlog_pos
  have hup : ∑ i : Fin t, 1 / (cv.v i : ℝ) ≤
      ((rankUpperQGen H0 (precomputeBoundsGen eps grid caps M) M row.a : ℚ) : ℝ) :=
    rankUpperQGen_ge_valley_sum H0 eps grid hgrid hvalid cv hver hslack hx htM haK
  linarith

/-- Unconditional `VerifiedBelow (2 ^ 23)` from `Collatz.ResidueSieve.verifiedBelow_10000000`
(`2 ^ 23 = 8388608 ≤ 10000000`). -/
theorem verifiedBelow_2pow23 : VerifiedBelow (2 ^ 23) :=
  verifiedBelow_mono (by decide) Collatz.ResidueSieve.verifiedBelow_10000000

/-- Height grid `[24..100, 110, 120, 140, 160, 190, 220]` starting above `H0 = 23`. -/
def heightGrid23 : List ℕ :=
  List.range' 24 77 ++ [110, 120, 140, 160, 190, 220]

/-- Three-row unimodular Farey cover of `[1, 10^16)` for unconditional `m ≤ 18`. -/
def fareyRows18 : List FareyRow :=
  [ { a := 1, b := 190507, p := 176251, q := 111202, r := 125743, s := 79335 },
    { a := 190508, b := 1483726, p := 2290209, q := 1444961, r := 301994, s := 190537 },
    { a := 1483727
      b := 9999999999999999
      p := 9881527843552324
      q := 6234549927241963
      r := 9115015689657667
      s := 5750934602875680 } ]

/-- **Unconditional exclusion of nontrivial `m`-cycles through `m ≤ 18`**
(zero external hypotheses and zero multi-rise search tables). -/
theorem noMCyclesUpTo_18 : NoMCyclesUpTo 18 :=
  noMCyclesUpTo_of_verified_gen 23 171982650873 (10 ^ 16) 18 heightGrid23 fareyRows18 []
    (by decide) verifiedBelow_2pow23 height_slack_23_le (by intro _ h; cases h)
    (by decide +kernel)

/-- Four-row unimodular Farey cover of `[1, 10^16)` for `m ≤ 37` from `shortCaps`. -/
def fareyRows37 : List FareyRow :=
  [ { a := 1, b := 79247, p := 50508, q := 31867, r := 75235, s := 47468 },
    { a := 79248, b := 188862, p := 176251, q := 111202, r := 125743, s := 79335 },
    { a := 188863, b := 10309803, p := 16181933, q := 10209663, r := 301994, s := 190537 },
    { a := 10309804
      b := 9999999999999999
      p := 9881527843552324
      q := 6234549927241963
      r := 9115015689657667
      s := 5750934602875680 } ]

/-- **Exclusion of nontrivial `m`-cycles through `m ≤ 37`** from `shortCaps` alone
(using unconditional `VerifiedBelow (2 ^ 23)` from `Collatz.ResidueSieve`). -/
theorem noMCyclesUpTo_37_of_shortCaps (hvalid : ∀ c ∈ shortCaps, c.Valid) :
    NoMCyclesUpTo 37 :=
  noMCyclesUpTo_of_verified_gen 23 171982650873 (10 ^ 16) 37 heightGrid23 fareyRows37 shortCaps
    (by decide) verifiedBelow_2pow23 height_slack_23_le hvalid (by decide +kernel)

/-- Unconditional `VerifiedBelow (2 ^ 25)` from `Collatz.ResidueSieve.verifiedBelow_2pow25`. -/
theorem verifiedBelow_2pow25 : VerifiedBelow (2 ^ 25) :=
  Collatz.ResidueSieve.verifiedBelow_2pow25

/-- Unconditional `VerifiedBelow (2 ^ 26)` from `Collatz.ResidueSieve.verifiedBelow_2pow26`. -/
theorem verifiedBelow_2pow26 : VerifiedBelow (2 ^ 26) :=
  Collatz.ResidueSieve.verifiedBelow_2pow26

/-- Height grid `[26..100, 110, 120, 140, 160, 190, 220]` starting above `H0 = 25`. -/
def heightGrid25 : List ℕ :=
  List.range' 26 75 ++ [110, 120, 140, 160, 190, 220]

/-- Height grid `[27..100, 110, 120, 140, 160, 190, 220]` starting above `H0 = 26`. -/
def heightGrid26 : List ℕ :=
  List.range' 27 74 ++ [110, 120, 140, 160, 190, 220]

/-- Three-row unimodular Farey cover of `[1, 10^16)` certifying `m ≤ 20`, `m ≤ 21`,
`m ≤ 38`, and `m ≤ 39`. -/
def fareyRows21 : List FareyRow :=
  [ { a := 1, b := 190536, p := 176251, q := 111202, r := 125743, s := 79335 },
    { a := 190537, b := 10781273, p := 16785921, q := 10590737, r := 301994, s := 190537 },
    { a := 10781274
      b := 9999999999999999
      p := 9881527843552324
      q := 6234549927241963
      r := 9115015689657667
      s := 5750934602875680 } ]

/-- **Unconditional exclusion of nontrivial `m`-cycles through `m ≤ 20`**
(from `VerifiedBelow (2 ^ 25)`, zero external hypotheses and zero search tables). -/
theorem noMCyclesUpTo_20 : NoMCyclesUpTo 20 :=
  noMCyclesUpTo_of_verified_gen 25 28663775144 (10 ^ 16) 20 heightGrid25 fareyRows21 []
    (by decide) verifiedBelow_2pow25 height_slack_25_le (by intro _ h; cases h)
    (by decide +kernel)

/-- **Unconditional exclusion of nontrivial `m`-cycles through `m ≤ 21`**
(from `VerifiedBelow (2 ^ 26)`, zero external hypotheses and zero search tables). -/
theorem noMCyclesUpTo_21 : NoMCyclesUpTo 21 :=
  noMCyclesUpTo_of_verified_gen 26 14331887572 (10 ^ 16) 21 heightGrid26 fareyRows21 []
    (by decide) verifiedBelow_2pow26 height_slack_26_le (by intro _ h; cases h)
    (by decide +kernel)

/-- **Exclusion of nontrivial `m`-cycles through `m ≤ 38`** from `shortCaps` alone
(using unconditional `VerifiedBelow (2 ^ 25)` from `Collatz.ResidueSieve`). -/
theorem noMCyclesUpTo_38_of_shortCaps (hvalid : ∀ c ∈ shortCaps, c.Valid) :
    NoMCyclesUpTo 38 :=
  noMCyclesUpTo_of_verified_gen 25 28663775144 (10 ^ 16) 38 heightGrid25 fareyRows21 shortCaps
    (by decide) verifiedBelow_2pow25 height_slack_25_le hvalid (by decide +kernel)

/-- **Exclusion of nontrivial `m`-cycles through `m ≤ 39`** from `shortCaps` alone
(using unconditional `VerifiedBelow (2 ^ 26)` from `Collatz.ResidueSieve`). -/
theorem noMCyclesUpTo_39_of_shortCaps (hvalid : ∀ c ∈ shortCaps, c.Valid) :
    NoMCyclesUpTo 39 :=
  noMCyclesUpTo_of_verified_gen 26 14331887572 (10 ^ 16) 39 heightGrid26 fareyRows21 shortCaps
    (by decide) verifiedBelow_2pow26 height_slack_26_le hvalid (by decide +kernel)

/-- Minimal 26-entry unrestricted `r ∈ {2, 3, 4}` cap list certifying `m ≤ 133` at `H0 = 71`. -/
def extendedCaps26 : List RiseCap :=
  [ ⟨2, 125, 130⟩,
    ⟨2, 60821, 60836⟩,
    ⟨2, 97951, 97965⟩,
    ⟨2, 151960, 151978⟩,
    ⟨2, 247533, 247549⟩,
    ⟨2, 384012, 384028⟩,
    ⟨2, 647476, 647493⟩,
    ⟨2, 1039710, 1039730⟩,
    ⟨2, 1600000, 1600019⟩,
    ⟨2, 2540000, 2540021⟩,
    ⟨2, 5888465, 5888484⟩,
    ⟨3, 1371, 1390⟩,
    ⟨3, 2228, 2246⟩,
    ⟨3, 3499, 3519⟩,
    ⟨3, 5582, 5604⟩,
    ⟨3, 8903, 8929⟩,
    ⟨3, 14197, 14227⟩,
    ⟨3, 22633, 22660⟩,
    ⟨3, 36078, 36106⟩,
    ⟨4, 74, 89⟩,
    ⟨4, 78, 91⟩,
    ⟨4, 125, 144⟩,
    ⟨4, 203, 223⟩,
    ⟨4, 333, 354⟩,
    ⟨4, 532, 554⟩,
    ⟨4, 852, 879⟩ ]

/-- 31-entry unrestricted `r ∈ {2, 3, 4}` cap list certifying `m ≤ 133` at `H0 = 71`
(extending `extendedCaps26` with 5 small entries from `shortCaps`). -/
def extendedCaps31 : List RiseCap :=
  [ ⟨2, 123, 128⟩,
    ⟨2, 125, 130⟩,
    ⟨2, 60821, 60836⟩,
    ⟨2, 97951, 97965⟩,
    ⟨2, 151960, 151978⟩,
    ⟨2, 247533, 247549⟩,
    ⟨2, 384012, 384028⟩,
    ⟨2, 647476, 647493⟩,
    ⟨2, 1039710, 1039730⟩,
    ⟨2, 1600000, 1600019⟩,
    ⟨2, 2540000, 2540021⟩,
    ⟨2, 5888465, 5888484⟩,
    ⟨3, 79, 88⟩,
    ⟨3, 203, 216⟩,
    ⟨3, 325, 340⟩,
    ⟨3, 522, 539⟩,
    ⟨3, 1371, 1390⟩,
    ⟨3, 2228, 2246⟩,
    ⟨3, 3499, 3519⟩,
    ⟨3, 5582, 5604⟩,
    ⟨3, 8903, 8929⟩,
    ⟨3, 14197, 14227⟩,
    ⟨3, 22633, 22660⟩,
    ⟨3, 36078, 36106⟩,
    ⟨4, 74, 89⟩,
    ⟨4, 78, 91⟩,
    ⟨4, 125, 144⟩,
    ⟨4, 203, 223⟩,
    ⟨4, 333, 354⟩,
    ⟨4, 532, 554⟩,
    ⟨4, 852, 879⟩ ]

/-- Sparse 7-height grid `[74, 75, 78, 81, 120, 190, 220]` sufficient to certify `m ≤ 133`. -/
def heightGrid133 : List ℕ :=
  [74, 75, 78, 81, 120, 190, 220]

/-- **Extended unrestricted `r ≤ 4` certificate (`m ≤ 133`)** using the minimal 26-entry
list `extendedCaps26`. -/
theorem noMCyclesUpTo_133_of_extendedCaps26
    (hV : VerifiedBelow (2 ^ 71))
    (hvalid : ∀ c ∈ extendedCaps26, c.Valid) :
    NoMCyclesUpTo 133 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10 ^ 32) 133 heightGrid133 fareyRows extendedCaps26
    (by decide) hV (by simpa using height_slack_71_le) hvalid (by decide +kernel)

/-- **Extended unrestricted `r ≤ 4` certificate (`m ≤ 133`)** from `VerifiedBelow (2 ^ 71)`
and the 31 unrestricted `r ∈ {2, 3, 4}` caps in `extendedCaps31`. -/
theorem noMCyclesUpTo_133_of_extendedCaps31
    (hV : VerifiedBelow (2 ^ 71))
    (hvalid : ∀ c ∈ extendedCaps31, c.Valid) :
    NoMCyclesUpTo 133 :=
  noMCyclesUpTo_of_verified_gen 71 1 (10 ^ 32) 133 heightGrid133 fareyRows extendedCaps31
    (by decide) hV (by simpa using height_slack_71_le) hvalid (by decide +kernel)

end MCycles
end Collatz
