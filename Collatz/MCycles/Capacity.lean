import Collatz.MCycles.LogBounds
import Collatz.MCycles.Valleys
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Single-rise height growth and modular multi-rise capacity DP (`F_H`)

Formalizes:
1. `RiseCap (r N B : ℕ)` and `RiseCap.Valid`: every positive odd start `< 2^N`
   consumes at most `B` odd steps across `r` consecutive rise-and-fall blocks.
2. Exact 1-leg log-height growth above `2^71`:
   `log₂(v' + 1) ≤ log₂(v + 1) - 1 + (584962500721156182 / 10^18) * k + 10^{-18}`.
3. The dynamic program `capacity caps H limit : Array ℕ` (matching
   `certificate.py`'s `capacity`), together with its monotonicity and soundness
   for any arc of `s ≤ limit` legs starting at a cycle valley `< 2^H`.
-/

namespace Collatz
namespace MCycles

open Finset

/-- Number of consecutive odd `T₁`-steps from odd `n`: `v₂(n + 1)`. -/
def riseLen (n : ℕ) : ℕ := padicValNat 2 (n + 1)

/-- Next odd valley after one full rise-and-fall block from odd `n`. -/
def nextValley (n : ℕ) : ℕ :=
  let k := riseLen n
  let peak := 3 ^ k * ((n + 1) / 2 ^ k) - 1
  peak / 2 ^ padicValNat 2 peak

/-- Total odd steps across `r` consecutive rise-and-fall blocks from `n`. -/
def oddStepsInBlocks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, n => riseLen n + oddStepsInBlocks r (nextValley n)

/-- Upper-bound certificate `(r, N, B)` asserting `B_r(N) ≤ B`. -/
structure RiseCap where
  r : ℕ
  N : ℕ
  B : ℕ
deriving DecidableEq, Repr

/-- `c : RiseCap` is valid if every odd `n < 2 ^ c.N` has at most `c.B` odd
steps across `c.r` consecutive rise-and-fall blocks. -/
def RiseCap.Valid (c : RiseCap) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → n < 2 ^ c.N → oddStepsInBlocks c.r n ≤ c.B

private lemma padicValNat_two_mul_odd {k q : ℕ} (hq : q % 2 = 1) :
    padicValNat 2 (2 ^ k * q) = k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : 2 ^ k * q ≠ 0 := by
    have hq0 : q ≠ 0 := by omega
    positivity
  apply le_antisymm
  · by_contra hlt
    have hk1 : k + 1 ≤ padicValNat 2 (2 ^ k * q) := by omega
    have hdvd : 2 ^ (k + 1) ∣ 2 ^ k * q := (padicValNat_dvd_iff_le hne).mpr hk1
    rw [Nat.pow_succ] at hdvd
    have hdvd2 : 2 ∣ q := by
      rcases hdvd with ⟨m, hm⟩
      have : 2 ^ k * q = 2 ^ k * (2 * m) := by linarith
      have hqm := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k) this
      exact ⟨m, hqm⟩
    omega
  · exact (padicValNat_dvd_iff_le hne).mp ⟨q, rfl⟩

private lemma odd_pow_three (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Any `TwoRise.Leg x y k l` ending at odd `y` deterministically has
`k = riseLen x` and `y = nextValley x`. -/
lemma leg_riseLen_and_nextValley {x y k l : ℕ} (hL : TwoRise.Leg x y k l)
    (hy : y % 2 = 1) : k = riseLen x ∧ y = nextValley x := by
  have haff := hL.affine
  have hpow : 2 ^ (k + l) * y + 2 ^ k = 2 ^ k * (2 ^ l * y + 1) := by
    rw [Nat.pow_add]; ring
  rw [hpow] at haff
  have hl1 : 1 ≤ l := hL.down
  have h2l_even : (2 ^ l * y) % 2 = 0 := by
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl1
    rw [Nat.pow_add, pow_one, mul_assoc]; omega
  have hleft_odd : (2 ^ l * y + 1) % 2 = 1 := by omega
  have hdvd_x : 2 ^ k ∣ x + 1 :=
    ((show Nat.Coprime 2 3 by decide).pow k k).dvd_of_dvd_mul_left ⟨2 ^ l * y + 1, haff.symm⟩
  obtain ⟨a, ha⟩ := hdvd_x
  have h3a : 2 ^ l * y + 1 = 3 ^ k * a := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ k)
    rw [haff, ha]; ring
  have ha_odd : a % 2 = 1 := by
    have h3odd := odd_pow_three k
    rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
    · have hmod : (3 ^ k * a) % 2 = ((3 ^ k) % 2) * (a % 2) % 2 := Nat.mul_mod _ _ _
      rw [h3odd, ha0] at hmod
      omega
    · exact ha1
  have hk_eq : k = riseLen x := by
    unfold riseLen
    rw [ha, padicValNat_two_mul_odd ha_odd]
  refine ⟨hk_eq, ?_⟩
  unfold nextValley
  rw [← hk_eq]
  dsimp only
  have hdiv_a : (x + 1) / 2 ^ k = a := by
    rw [ha, Nat.mul_div_right _ (by positivity)]
  rw [hdiv_a]
  have hpeak : 3 ^ k * a - 1 = 2 ^ l * y := by omega
  rw [hpeak, padicValNat_two_mul_odd hy, Nat.mul_div_right _ (by positivity)]

/-- Along any `CycleValleys`, `r` consecutive legs starting at `i` consume
`oddStepsInBlocks r (cv.v i)` odd steps. -/
lemma CycleValleys.arc_oddSteps_eq {t x : ℕ} (cv : CycleValleys t x)
    (i : Fin t) (r : ℕ) :
    ∑ u ∈ range r, cv.k (cv.shift i u) = oddStepsInBlocks r (cv.v i) := by
  induction r generalizing i with
  | zero => simp [oddStepsInBlocks]
  | succ r ih =>
    have hshift : ∀ u, cv.shift (cv.shift i 1) u = cv.shift i (u + 1) := by
      intro u; ext; simp only [CycleValleys.shift]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 u]
    obtain ⟨hk, hv⟩ := leg_riseLen_and_nextValley (cv.shift_one_leg i)
      (cv.valley_odd (cv.shift i 1))
    rw [Finset.sum_range_succ', cv.shift_zero, add_comm, oddStepsInBlocks, ← hk, ← hv, ← ih]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by rw [hshift]

/-- Continuous height `log₂(v + 1)`. -/
noncomputable def xHeight (v : ℕ) : ℝ :=
  Real.log ((v : ℝ) + 1) / Real.log 2

/-- For odd `v`, `v < 2 ^ N` is exact (`↔`) with `xHeight v ≤ N`. -/
lemma odd_lt_two_pow_iff_xHeight_le {v N : ℕ} (hodd : v % 2 = 1) :
    v < 2 ^ N ↔ xHeight v ≤ (N : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv1 : (0 : ℝ) < (v : ℝ) + 1 := by positivity
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hparity : v < 2 ^ N ↔ v + 1 ≤ 2 ^ N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have heven : (2 ^ N) % 2 = 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
        rw [Nat.pow_add, pow_one]; omega
      omega
  rw [hparity]
  unfold xHeight
  rw [div_le_iff₀ hl2]
  have hlog2N : (N : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ N) := by
    rw [Real.log_pow]
  rw [hlog2N, Real.log_le_log_iff hv1 hpow_pos]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- Integer height step: `2 ^ (k + 1) * (y + 1) ≤ 3 ^ k * (x + 1) + 2 ^ k`. -/
lemma leg_nat_height_step {x y k l : ℕ} (hL : TwoRise.Leg x y k l) :
    2 ^ (k + 1) * (y + 1) ≤ 3 ^ k * (x + 1) + 2 ^ k := by
  have hpow : 2 ^ (k + 1) ≤ 2 ^ (k + l) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hL.down k)
  have hmul : 2 ^ (k + 1) * y ≤ 2 ^ (k + l) * y := Nat.mul_le_mul_right y hpow
  have haff := hL.affine
  have h2k1 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; ring
  linarith

/-- Real log-height step above `2 ^ 71`. -/
lemma leg_xHeight_step {x y k l : ℕ} (hL : TwoRise.Leg x y k l) (hx71 : 2 ^ 71 < x) :
    xHeight y ≤ xHeight x - 1 +
      ((584962500721156182 : ℝ) / 10 ^ 18) * (k : ℝ) + 1 / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx1 : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hy1 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hstepR : (2 : ℝ) ^ (k + 1) * ((y : ℝ) + 1) ≤
      (3 : ℝ) ^ k * ((x : ℝ) + 1) + (2 : ℝ) ^ k := by
    exact_mod_cast leg_nat_height_step hL
  have h23_le : ((2 : ℝ) / 3) ^ k ≤ 2 / 3 := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hL.up
    rw [pow_add, pow_one]
    have : ((2 : ℝ) / 3) ^ k' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hx71R : (2 : ℝ) ^ 71 < (x : ℝ) + 1 := by
    have : 2 ^ 71 < x + 1 := by omega
    exact_mod_cast this
  have herr_factor : (3 : ℝ) ^ k * ((x : ℝ) + 1) + (2 : ℝ) ^ k ≤
      (3 : ℝ) ^ k * ((x : ℝ) + 1) * (1 + (2 / 3 : ℝ) / 2 ^ 71) := by
    have hdiv : ((2 : ℝ) / 3) ^ k / ((x : ℝ) + 1) ≤ (2 / 3 : ℝ) / 2 ^ 71 := by
      calc ((2 : ℝ) / 3) ^ k / ((x : ℝ) + 1)
          ≤ (2 / 3 : ℝ) / ((x : ℝ) + 1) :=
            div_le_div_of_nonneg_right h23_le hx1.le
        _ ≤ (2 / 3 : ℝ) / 2 ^ 71 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hx71R.le
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have hrew : (2 : ℝ) ^ k = (3 : ℝ) ^ k * ((x : ℝ) + 1) *
        (((2 : ℝ) / 3) ^ k / ((x : ℝ) + 1)) := by
      rw [div_pow]
      field_simp
    rw [hrew]
    nlinarith [mul_pos h3k_pos hx1]
  have hcomb : (2 : ℝ) ^ (k + 1) * ((y : ℝ) + 1) ≤
      (3 : ℝ) ^ k * ((x : ℝ) + 1) * (1 + (2 / 3 : ℝ) / 2 ^ 71) :=
    hstepR.trans herr_factor
  have hlog := Real.log_le_log (by positivity) hcomb
  rw [Real.log_mul (by positivity) hy1.ne', Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hx1.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hdiv2 : xHeight y ≤ xHeight x - 1 +
      (k : ℝ) * (Real.log 3 / Real.log 2 - 1) +
      Real.log (1 + (2 / 3 : ℝ) / 2 ^ 71) / Real.log 2 := by
    unfold xHeight
    rw [div_le_iff₀ hl2]
    have hcalc : (Real.log ((x : ℝ) + 1) / Real.log 2 - 1 +
        (k : ℝ) * (Real.log 3 / Real.log 2 - 1) +
        Real.log (1 + (2 / 3 : ℝ) / 2 ^ 71) / Real.log 2) * Real.log 2 =
        Real.log ((x : ℝ) + 1) + (k : ℝ) * Real.log 3 - ((k : ℝ) + 1) * Real.log 2 +
          Real.log (1 + (2 / 3 : ℝ) / 2 ^ 71) := by
      field_simp
      ring
    rw [hcalc]
    linarith
  have hg := mul_le_mul_of_nonneg_left log3_div_log2_sub_one_le (Nat.cast_nonneg k)
  have hs := height_slack_71_le
  linarith

/-- Summed log-height bound across `s` consecutive cycle legs starting at `< 2^H`. -/
lemma CycleValleys.arc_xHeight_le {t x : ℕ} (cv : CycleValleys t x)
    (hV : VerifiedBelow (2 ^ 71)) (hx : 2 < x)
    {H : ℕ} {i : Fin t} (hH : cv.v i < 2 ^ H) (s : ℕ) :
    xHeight (cv.v (cv.shift i s)) ≤ (H : ℝ) - (s : ℝ) +
      ((584962500721156182 : ℝ) / 10 ^ 18) *
        (∑ u ∈ range s, cv.k (cv.shift i u) : ℝ) + (s : ℝ) / 10 ^ 18 := by
  induction s with
  | zero =>
    rw [cv.shift_zero]
    simpa using (odd_lt_two_pow_iff_xHeight_le (cv.valley_odd i)).mp hH
  | succ s ih =>
    rw [cv.shift_succ, Finset.sum_range_succ]
    have hstep := leg_xHeight_step (cv.shift_one_leg (cv.shift i s))
      (cv.valley_gt_two_pow_of_verified (by decide) hV hx (cv.shift i s))
    push_cast
    linarith

/-- Scale `10^18` and slope numerator `584962500721156182` from `certificate.py`. -/
def capScale : ℤ := 10 ^ 18
def capSlope : ℤ := 584962500721156182

/-- CPS helper forcing Lean's call-by-name kernel reducer to evaluate `x : ℕ` to a
`NatLit` literal once before substituting it into `k`, preventing exponential AST
duplication across DP steps. -/
@[inline] def withEvalNat {α : Type} (x : ℕ) (k : ℕ → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (n + 1)

@[simp] lemma withEvalNat_eq {α : Type} (x : ℕ) (k : ℕ → α) :
    withEvalNat x k = k x := by
  cases x <;> rfl

/-- Eager `min` forcing both arguments to `NatLit` before branching. -/
@[inline] def fastMin (a b : ℕ) : ℕ :=
  withEvalNat a (fun a' => withEvalNat b (fun b' => min a' b'))

@[simp] lemma fastMin_eq (a b : ℕ) : fastMin a b = min a b := by
  simp [fastMin]

/-- Scaled height numerator `y_i = (H - i) * 10^18 + g * F_i + i`. -/
def scaledHeightNum (H i Fi : ℕ) : ℤ :=
  ((H : ℤ) - (i : ℤ)) * capScale + capSlope * (Fi : ℤ) + (i : ℤ)

/-- Raw DP loop of `capacity` (before the monotone prefix-max pass). -/
def capacityRawAux (caps : List RiseCap) (H limit : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, f => f
  | rem + 1, f =>
    let s := limit - rem
    let i1 := s - 1
    let fi1 := f.getD i1 0
    let y1 := scaledHeightNum H i1 fi1
    withEvalNat (fi1 + (y1 / capScale).toNat) fun cand1 =>
      let best := caps.foldl (fun acc c =>
        if 1 ≤ c.r ∧ c.r ≤ s then
          let i := s - c.r
          let fi := f.getD i 0
          let y := scaledHeightNum H i fi
          if y ≤ (c.N : ℤ) * capScale then
            fastMin acc (fi + c.B)
          else acc
        else acc) cand1
      withEvalNat best fun bestVal =>
        capacityRawAux caps H limit rem (f.push bestVal)

def capacityRaw (caps : List RiseCap) (H limit : ℕ) : Array ℕ :=
  capacityRawAux caps H limit limit #[0]

/-- Prefix-maximum pass ensuring `F_H` is nondecreasing. -/
def prefixMaxList : ℕ → List ℕ → List ℕ
  | _, [] => []
  | cur, x :: xs =>
    withEvalNat (max cur x) fun m =>
      m :: prefixMaxList m xs

def capacity (caps : List RiseCap) (H limit : ℕ) : Array ℕ :=
  (prefixMaxList 0 (capacityRaw caps H limit).toList).toArray

private lemma prefixMaxList_length (cur : ℕ) (xs : List ℕ) :
    (prefixMaxList cur xs).length = xs.length := by
  induction xs generalizing cur with
  | nil => rfl
  | cons x xs ih => simp [prefixMaxList, ih]

private lemma le_prefixMaxList_getD (cur : ℕ) (xs : List ℕ) (idx : ℕ) :
    xs.getD idx 0 ≤ (prefixMaxList cur xs).getD idx 0 := by
  induction xs generalizing cur idx with
  | nil => simp [prefixMaxList]
  | cons x xs ih =>
    cases idx with
    | zero => simp [prefixMaxList]
    | succ idx => simpa [prefixMaxList] using ih (max cur x) idx

private lemma prefixMaxList_mono_aux (cur : ℕ) (xs : List ℕ) :
    (∀ idx < xs.length, cur ≤ (prefixMaxList cur xs).getD idx 0) ∧
      ∀ a b, a ≤ b → b < xs.length →
        (prefixMaxList cur xs).getD a 0 ≤ (prefixMaxList cur xs).getD b 0 := by
  induction xs generalizing cur with
  | nil => simp [prefixMaxList]
  | cons x xs ih =>
    obtain ⟨hcur, hmono⟩ := ih (max cur x)
    refine ⟨?_, ?_⟩
    · intro idx hidx
      cases idx with
      | zero => simp [prefixMaxList]
      | succ idx =>
        simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
        simpa [prefixMaxList] using le_trans (le_max_left cur x) (hcur idx hidx)
    · intro a b hab hb
      cases a with
      | zero =>
        cases b with
        | zero => exact le_rfl
        | succ b =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hb
          simpa [prefixMaxList] using hcur b hb
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hb
          simpa [prefixMaxList] using hmono a b (by omega) hb

private lemma toArray_getD_eq (xs : List ℕ) (idx : ℕ) :
    xs.toArray.getD idx 0 = xs.getD idx 0 := by
  by_cases h : idx < xs.length
  · simp [Array.getD, List.getD, h]
  · simp [Array.getD, List.getD, h]

private lemma toList_getD_eq (f : Array ℕ) (idx : ℕ) :
    f.toList.getD idx 0 = f.getD idx 0 := by
  rw [← toArray_getD_eq, Array.toArray_toList]

private lemma push_getD_lt (f : Array ℕ) (x idx : ℕ) (h : idx < f.size) :
    (f.push x).getD idx 0 = f.getD idx 0 := by
  have hlen : idx < f.toList.length := by simpa using h
  rw [← toList_getD_eq, ← toList_getD_eq, Array.toList_push]
  simp only [List.getD, List.getElem?_append_left hlen]

private lemma push_getD_eq (f : Array ℕ) (x : ℕ) :
    (f.push x).getD f.size 0 = x := by
  rw [← toList_getD_eq, Array.toList_push, ← Array.length_toList]
  simp [List.getD]

private lemma capacityRawAux_props (caps : List RiseCap) (H limit : ℕ) :
    ∀ rem (f : Array ℕ), rem ≤ limit → f.size = limit - rem + 1 →
      (capacityRawAux caps H limit rem f).size = limit + 1 ∧
        (∀ idx < f.size, (capacityRawAux caps H limit rem f).getD idx 0 = f.getD idx 0) := by
  intro rem
  induction rem with
  | zero =>
    intro f _ hf
    simp [capacityRawAux, hf]
  | succ rem ih =>
    intro f hrem hf
    simp only [capacityRawAux, withEvalNat_eq, fastMin_eq]
    set best := caps.foldl (fun acc c =>
      if 1 ≤ c.r ∧ c.r ≤ limit - rem then
        let i := limit - rem - c.r
        let fi := f.getD i 0
        let y := scaledHeightNum H i fi
        if y ≤ (c.N : ℤ) * capScale then min acc (fi + c.B) else acc
      else acc)
      (f.getD (limit - rem - 1) 0 +
        (scaledHeightNum H (limit - rem - 1) (f.getD (limit - rem - 1) 0) / capScale).toNat)
    have hf' : (f.push best).size = limit - rem + 1 := by
      rw [Array.size_push, hf]; omega
    obtain ⟨hsz, hpres⟩ := ih (f.push best) (by omega) hf'
    refine ⟨hsz, fun idx hidx => ?_⟩
    have hidx' : idx < (f.push best).size := by rw [Array.size_push]; omega
    rw [hpres idx hidx', push_getD_lt f best idx hidx]

lemma capacityRaw_size (caps : List RiseCap) (H limit : ℕ) :
    (capacityRaw caps H limit).size = limit + 1 :=
  (capacityRawAux_props caps H limit limit #[0] le_rfl (by simp)).1

lemma capacity_size (caps : List RiseCap) (H limit : ℕ) :
    (capacity caps H limit).size = limit + 1 := by
  unfold capacity
  rw [List.size_toArray, prefixMaxList_length, Array.length_toList, capacityRaw_size]

/-- `capacity caps H limit` is monotone nondecreasing across `0 .. limit`. -/
theorem capacity_mono (caps : List RiseCap) (H limit : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ limit) :
    (capacity caps H limit).getD a 0 ≤ (capacity caps H limit).getD b 0 := by
  have hlen : (capacityRaw caps H limit).toList.length = limit + 1 := by
    rw [Array.length_toList, capacityRaw_size]
  have h := (prefixMaxList_mono_aux 0 (capacityRaw caps H limit).toList).2 a b hab
    (by rw [hlen]; omega)
  unfold capacity
  rw [toArray_getD_eq, toArray_getD_eq]
  exact h

private lemma foldl_riseCap_sound {caps : List RiseCap}
    (hvalid : ∀ c ∈ caps, c.Valid)
    {t x : ℕ} (cv : CycleValleys t x)
    (hV : VerifiedBelow (2 ^ 71)) (hx : 2 < x)
    {H s : ℕ} {i : Fin t} (hH : cv.v i < 2 ^ H)
    (f : Array ℕ)
    (hf_bound : ∀ u < s, ∑ j ∈ range u, cv.k (cv.shift i j) ≤ f.getD u 0)
    (init : ℕ) (hinit : ∑ j ∈ range s, cv.k (cv.shift i j) ≤ init) :
    ∑ j ∈ range s, cv.k (cv.shift i j) ≤
      caps.foldl (fun acc c =>
        if 1 ≤ c.r ∧ c.r ≤ s then
          let idx := s - c.r
          let fi := f.getD idx 0
          let y := scaledHeightNum H idx fi
          if y ≤ (c.N : ℤ) * capScale then min acc (fi + c.B) else acc
        else acc) init := by
  induction caps generalizing init with
  | nil => exact hinit
  | cons c cs ih =>
    have hc_val : c.Valid := hvalid c (List.mem_cons_self ..)
    have hcs_val : ∀ c' ∈ cs, c'.Valid := fun c' hc' => hvalid c' (List.mem_cons_of_mem c hc')
    simp only [List.foldl_cons]
    apply ih hcs_val
    split_ifs with hr hy
    · refine le_min hinit ?_
      have hidx_lt : s - c.r < s := by omega
      have hSi := hf_bound (s - c.r) hidx_lt
      have hxH := cv.arc_xHeight_le hV hx hH (s - c.r)
      have hxH_y : xHeight (cv.v (cv.shift i (s - c.r))) ≤
          (scaledHeightNum H (s - c.r) (f.getD (s - c.r) 0) : ℝ) / (capScale : ℝ) := by
        unfold scaledHeightNum capScale capSlope
        have hSiR : (∑ u ∈ range (s - c.r), cv.k (cv.shift i u) : ℝ) ≤
            (f.getD (s - c.r) 0 : ℝ) := by exact_mod_cast hSi
        push_cast
        have hdiv : ((H : ℝ) - ((s - c.r : ℕ) : ℝ) +
            584962500721156182 * (f.getD (s - c.r) 0 : ℝ) / 10 ^ 18 +
            ((s - c.r : ℕ) : ℝ) / 10 ^ 18) =
            (((H : ℝ) - ((s - c.r : ℕ) : ℝ)) * 10 ^ 18 +
              584962500721156182 * (f.getD (s - c.r) 0 : ℝ) + ((s - c.r : ℕ) : ℝ)) / 10 ^ 18 := by
          field_simp
        linarith
      have hyR : (scaledHeightNum H (s - c.r) (f.getD (s - c.r) 0) : ℝ) / (capScale : ℝ) ≤
          (c.N : ℝ) := by
        have hy' : (scaledHeightNum H (s - c.r) (f.getD (s - c.r) 0) : ℝ) ≤
            (c.N : ℝ) * (capScale : ℝ) := by exact_mod_cast hy
        unfold capScale at hy' ⊢
        push_cast at hy' ⊢
        rw [div_le_iff₀ (by positivity)]
        exact hy'
      have hv_lt : cv.v (cv.shift i (s - c.r)) < 2 ^ c.N :=
        (odd_lt_two_pow_iff_xHeight_le (cv.valley_odd _)).mpr (hxH_y.trans hyR)
      have hcapB : ∑ u ∈ range c.r, cv.k (cv.shift (cv.shift i (s - c.r)) u) ≤ c.B := by
        rw [cv.arc_oddSteps_eq]
        exact hc_val _ (cv.valley_odd _) hv_lt
      have hsplit : ∑ j ∈ range s, cv.k (cv.shift i j) =
          ∑ j ∈ range (s - c.r), cv.k (cv.shift i j) +
            ∑ u ∈ range c.r, cv.k (cv.shift (cv.shift i (s - c.r)) u) := by
        have hsr : s = (s - c.r) + c.r := by omega
        conv_lhs => rw [hsr, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1; ext; simp only [CycleValleys.shift]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hsplit]
      exact Nat.add_le_add hSi hcapB
    · exact hinit
    · exact hinit

/-- **Soundness of `capacity`**: under `VerifiedBelow (2 ^ 71)` and valid `caps`,
every arc of `s ≤ limit` legs starting at a valley `< 2^H` has at most
`(capacity caps H limit).getD s 0` odd steps. -/
theorem capacity_arc_bound {caps : List RiseCap} (hvalid : ∀ c ∈ caps, c.Valid)
    {t x : ℕ} (cv : CycleValleys t x) (hV : VerifiedBelow (2 ^ 71)) (hx : 2 < x)
    {H limit s : ℕ} {i : Fin t} (hH : cv.v i < 2 ^ H) (hs : s ≤ limit) :
    ∑ u ∈ range s, cv.k (cv.shift i u) ≤ (capacity caps H limit).getD s 0 := by
  suffices hraw : ∀ u ≤ limit,
      ∑ j ∈ range u, cv.k (cv.shift i j) ≤ (capacityRaw caps H limit).getD u 0 by
    have h1 := hraw s hs
    have h2 := le_prefixMaxList_getD 0 (capacityRaw caps H limit).toList s
    rw [toList_getD_eq] at h2
    unfold capacity
    rw [toArray_getD_eq]
    exact h1.trans h2
  have hstep : ∀ rem (f : Array ℕ), rem ≤ limit → f.size = limit - rem + 1 →
      (∀ u < f.size, ∑ j ∈ range u, cv.k (cv.shift i j) ≤ f.getD u 0) →
      ∀ u ≤ limit, ∑ j ∈ range u, cv.k (cv.shift i j) ≤
        (capacityRawAux caps H limit rem f).getD u 0 := by
    intro rem
    induction rem with
    | zero =>
      intro f _ hf hfb u hu
      simp only [capacityRawAux]
      exact hfb u (by omega)
    | succ rem ih =>
      intro f hrem hf hfb u hu
      simp only [capacityRawAux, withEvalNat_eq, fastMin_eq]
      let s_cur := limit - rem
      have hs_pos : 1 ≤ s_cur := by omega
      have hs_sz : f.size = s_cur := by omega
      let i1 := s_cur - 1
      have hi1_lt : i1 < f.size := by omega
      have hSi1 := hfb i1 hi1_lt
      have hxH1 := cv.arc_xHeight_le hV hx hH i1
      have hxH1_y : xHeight (cv.v (cv.shift i i1)) ≤
          (scaledHeightNum H i1 (f.getD i1 0) : ℝ) / (capScale : ℝ) := by
        unfold scaledHeightNum capScale capSlope
        have hSiR : (∑ u ∈ range i1, cv.k (cv.shift i u) : ℝ) ≤ (f.getD i1 0 : ℝ) := by
          exact_mod_cast hSi1
        push_cast
        have hdiv : ((H : ℝ) - (i1 : ℝ) +
            584962500721156182 * (f.getD i1 0 : ℝ) / 10 ^ 18 + (i1 : ℝ) / 10 ^ 18) =
            (((H : ℝ) - (i1 : ℝ)) * 10 ^ 18 +
              584962500721156182 * (f.getD i1 0 : ℝ) + (i1 : ℝ)) / 10 ^ 18 := by
          field_simp
        linarith
      have hki1_xH : (cv.k (cv.shift i i1) : ℝ) ≤ xHeight (cv.v (cv.shift i i1)) := by
        have hsh := (cv.shift_one_leg (cv.shift i i1)).shift
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold xHeight
        rw [le_div_iff₀ hl2]
        have hlog2k : (cv.k (cv.shift i i1) : ℝ) * Real.log 2 =
            Real.log ((2 : ℝ) ^ cv.k (cv.shift i i1)) := by rw [Real.log_pow]
        rw [hlog2k]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hsh)
      have hki1_Z : (cv.k (cv.shift i i1) : ℤ) ≤
          scaledHeightNum H i1 (f.getD i1 0) / capScale := by
        have hR : (cv.k (cv.shift i i1) : ℝ) * (capScale : ℝ) ≤
            (scaledHeightNum H i1 (f.getD i1 0) : ℝ) := by
          unfold capScale at hxH1_y ⊢
          push_cast at hxH1_y ⊢
          have := hki1_xH.trans hxH1_y
          rwa [le_div_iff₀ (by positivity)] at this
        have hZ : (cv.k (cv.shift i i1) : ℤ) * capScale ≤
            scaledHeightNum H i1 (f.getD i1 0) := by exact_mod_cast hR
        exact Int.le_ediv_of_mul_le (by decide : (0 : ℤ) < capScale) hZ
      have hki1_nat : cv.k (cv.shift i i1) ≤
          (scaledHeightNum H i1 (f.getD i1 0) / capScale).toNat := by
        omega
      have hcand1 : ∑ j ∈ range s_cur, cv.k (cv.shift i j) ≤
          f.getD i1 0 + (scaledHeightNum H i1 (f.getD i1 0) / capScale).toNat := by
        have hsc : s_cur = i1 + 1 := by omega
        rw [hsc, Finset.sum_range_succ]
        exact Nat.add_le_add hSi1 hki1_nat
      have hbest := foldl_riseCap_sound hvalid cv hV hx hH f
        (fun u' hu' => hfb u' (by omega)) _ hcand1
      set best := caps.foldl (fun acc c =>
        if 1 ≤ c.r ∧ c.r ≤ s_cur then
          let idx := s_cur - c.r
          let fi := f.getD idx 0
          let y := scaledHeightNum H idx fi
          if y ≤ (c.N : ℤ) * capScale then min acc (fi + c.B) else acc
        else acc)
        (f.getD i1 0 + (scaledHeightNum H i1 (f.getD i1 0) / capScale).toNat)
      refine ih (f.push best) (by omega) (by rw [Array.size_push]; omega) ?_ u hu
      intro w hw
      rw [Array.size_push] at hw
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | rfl
      · rw [push_getD_lt f best w hlt]
        exact hfb w hlt
      · rw [push_getD_eq f best, hs_sz]
        exact hbest
  exact hstep limit #[0] le_rfl (by simp) (fun u hu => by
    have : u = 0 := by simp at hu; omega
    subst this; simp)

/-! ## Parameterized `(H0 eps : ℕ)` height-step and multi-rise capacity DP -/

/-- Parameterized real log-height step above `2 ^ H0` with outward leg slack `eps / 10^18`. -/
lemma leg_xHeight_step_gen {H0 eps x y k l : ℕ} (hL : TwoRise.Leg x y k l)
    (hxH0 : 2 ^ H0 ≤ x)
    (hslack : Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2 ≤ (eps : ℝ) / 10 ^ 18) :
    xHeight y ≤ xHeight x - 1 +
      ((584962500721156182 : ℝ) / 10 ^ 18) * (k : ℝ) + (eps : ℝ) / 10 ^ 18 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx1 : (0 : ℝ) < (x : ℝ) + 1 := by positivity
  have hy1 : (0 : ℝ) < (y : ℝ) + 1 := by positivity
  have hstepR : (2 : ℝ) ^ (k + 1) * ((y : ℝ) + 1) ≤
      (3 : ℝ) ^ k * ((x : ℝ) + 1) + (2 : ℝ) ^ k := by
    exact_mod_cast leg_nat_height_step hL
  have h23_le : ((2 : ℝ) / 3) ^ k ≤ 2 / 3 := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hL.up
    rw [pow_add, pow_one]
    have : ((2 : ℝ) / 3) ^ k' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hxH0R : (2 : ℝ) ^ H0 < (x : ℝ) + 1 := by
    have : 2 ^ H0 < x + 1 := by omega
    exact_mod_cast this
  have herr_factor : (3 : ℝ) ^ k * ((x : ℝ) + 1) + (2 : ℝ) ^ k ≤
      (3 : ℝ) ^ k * ((x : ℝ) + 1) * (1 + (2 / 3 : ℝ) / 2 ^ H0) := by
    have hdiv : ((2 : ℝ) / 3) ^ k / ((x : ℝ) + 1) ≤ (2 / 3 : ℝ) / 2 ^ H0 := by
      calc ((2 : ℝ) / 3) ^ k / ((x : ℝ) + 1)
          ≤ (2 / 3 : ℝ) / ((x : ℝ) + 1) :=
            div_le_div_of_nonneg_right h23_le hx1.le
        _ ≤ (2 / 3 : ℝ) / 2 ^ H0 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hxH0R.le
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    have hrew : (2 : ℝ) ^ k = (3 : ℝ) ^ k * ((x : ℝ) + 1) *
        (((2 : ℝ) / 3) ^ k / ((x : ℝ) + 1)) := by
      rw [div_pow]
      field_simp
    rw [hrew]
    nlinarith [mul_pos h3k_pos hx1]
  have hcomb : (2 : ℝ) ^ (k + 1) * ((y : ℝ) + 1) ≤
      (3 : ℝ) ^ k * ((x : ℝ) + 1) * (1 + (2 / 3 : ℝ) / 2 ^ H0) :=
    hstepR.trans herr_factor
  have hlog := Real.log_le_log (by positivity) hcomb
  rw [Real.log_mul (by positivity) hy1.ne', Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hx1.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hdiv2 : xHeight y ≤ xHeight x - 1 +
      (k : ℝ) * (Real.log 3 / Real.log 2 - 1) +
      Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2 := by
    unfold xHeight
    rw [div_le_iff₀ hl2]
    have hcalc : (Real.log ((x : ℝ) + 1) / Real.log 2 - 1 +
        (k : ℝ) * (Real.log 3 / Real.log 2 - 1) +
        Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2) * Real.log 2 =
        Real.log ((x : ℝ) + 1) + (k : ℝ) * Real.log 3 - ((k : ℝ) + 1) * Real.log 2 +
          Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) := by
      field_simp
      ring
    rw [hcalc]
    linarith
  have hg := mul_le_mul_of_nonneg_left log3_div_log2_sub_one_le (Nat.cast_nonneg k)
  linarith

/-- Parameterized summed log-height bound across `s` consecutive cycle legs starting at `< 2^H`. -/
lemma CycleValleys.arc_xHeight_le_gen {t x H0 eps : ℕ} (cv : CycleValleys t x)
    (hV : VerifiedBelow (2 ^ H0)) (hx : 2 < x)
    (hslack : Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2 ≤ (eps : ℝ) / 10 ^ 18)
    {H : ℕ} {i : Fin t} (hH : cv.v i < 2 ^ H) (s : ℕ) :
    xHeight (cv.v (cv.shift i s)) ≤ (H : ℝ) - (s : ℝ) +
      ((584962500721156182 : ℝ) / 10 ^ 18) *
        (∑ u ∈ range s, cv.k (cv.shift i u) : ℝ) + (eps : ℝ) * (s : ℝ) / 10 ^ 18 := by
  induction s with
  | zero =>
    rw [cv.shift_zero]
    simpa using (odd_lt_two_pow_iff_xHeight_le (cv.valley_odd i)).mp hH
  | succ s ih =>
    rw [cv.shift_succ, Finset.sum_range_succ]
    have hstep := leg_xHeight_step_gen (cv.shift_one_leg (cv.shift i s))
      (cv.valley_ge_of_verified hV hx (cv.shift i s)) hslack
    push_cast
    have hadd : (eps : ℝ) * (s : ℝ) / 10 ^ 18 + (eps : ℝ) / 10 ^ 18 =
        (eps : ℝ) * ((s : ℝ) + 1) / 10 ^ 18 := by ring
    linarith

/-- Parameterized scaled height numerator `10^18 * (H - i) + g * F_i + eps * i`. -/
def scaledHeightNumEps (eps H i Fi : ℕ) : ℤ :=
  capScale * ((H : ℤ) - (i : ℤ)) + capSlope * (Fi : ℤ) + (eps : ℤ) * (i : ℤ)

/-- Parameterized raw DP loop of `capacityEps`. -/
def capacityRawAuxEps (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, f => f
  | rem + 1, f =>
    let s := limit - rem
    let i1 := s - 1
    let fi1 := f.getD i1 0
    let y1 := scaledHeightNumEps eps H i1 fi1
    withEvalNat (fi1 + (y1 / capScale).toNat) fun cand1 =>
      let best := caps.foldl (fun acc c =>
        if 1 ≤ c.r ∧ c.r ≤ s then
          let i := s - c.r
          let fi := f.getD i 0
          let y := scaledHeightNumEps eps H i fi
          if y ≤ capScale * (c.N : ℤ) then
            fastMin acc (fi + c.B)
          else acc
        else acc) cand1
      withEvalNat best fun bestVal =>
        capacityRawAuxEps eps caps H limit rem (f.push bestVal)

def capacityRawEps (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) : Array ℕ :=
  capacityRawAuxEps eps caps H limit limit #[0]

def capacityEps (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) : Array ℕ :=
  (prefixMaxList 0 (capacityRawEps eps caps H limit).toList).toArray

private lemma capacityRawAuxEps_props (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) :
    ∀ rem (f : Array ℕ), rem ≤ limit → f.size = limit - rem + 1 →
      (capacityRawAuxEps eps caps H limit rem f).size = limit + 1 ∧
        (∀ idx < f.size, (capacityRawAuxEps eps caps H limit rem f).getD idx 0 = f.getD idx 0) := by
  intro rem
  induction rem with
  | zero =>
    intro f _ hf
    simp [capacityRawAuxEps, hf]
  | succ rem ih =>
    intro f hrem hf
    simp only [capacityRawAuxEps, withEvalNat_eq, fastMin_eq]
    set best := caps.foldl (fun acc c =>
      if 1 ≤ c.r ∧ c.r ≤ limit - rem then
        let i := limit - rem - c.r
        let fi := f.getD i 0
        let y := scaledHeightNumEps eps H i fi
        if y ≤ capScale * (c.N : ℤ) then min acc (fi + c.B) else acc
      else acc)
      (f.getD (limit - rem - 1) 0 +
        (scaledHeightNumEps eps H (limit - rem - 1) (f.getD (limit - rem - 1) 0) / capScale).toNat)
    have hf' : (f.push best).size = limit - rem + 1 := by
      rw [Array.size_push, hf]; omega
    obtain ⟨hsz, hpres⟩ := ih (f.push best) (by omega) hf'
    refine ⟨hsz, fun idx hidx => ?_⟩
    have hidx' : idx < (f.push best).size := by rw [Array.size_push]; omega
    rw [hpres idx hidx', push_getD_lt f best idx hidx]

lemma capacityRawEps_size (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) :
    (capacityRawEps eps caps H limit).size = limit + 1 :=
  (capacityRawAuxEps_props eps caps H limit limit #[0] le_rfl (by simp)).1

lemma capacityEps_size (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) :
    (capacityEps eps caps H limit).size = limit + 1 := by
  unfold capacityEps
  rw [List.size_toArray, prefixMaxList_length, Array.length_toList, capacityRawEps_size]

/-- `capacityEps eps caps H limit` is monotone nondecreasing across `0 .. limit`. -/
theorem capacityEps_mono (eps : ℕ) (caps : List RiseCap) (H limit : ℕ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ limit) :
    (capacityEps eps caps H limit).getD a 0 ≤ (capacityEps eps caps H limit).getD b 0 := by
  have hlen : (capacityRawEps eps caps H limit).toList.length = limit + 1 := by
    rw [Array.length_toList, capacityRawEps_size]
  have h := (prefixMaxList_mono_aux 0 (capacityRawEps eps caps H limit).toList).2 a b hab
    (by rw [hlen]; omega)
  unfold capacityEps
  rw [toArray_getD_eq, toArray_getD_eq]
  exact h

private lemma foldl_riseCap_sound_eps {H0 eps : ℕ} {caps : List RiseCap}
    (hvalid : ∀ c ∈ caps, c.Valid)
    {t x : ℕ} (cv : CycleValleys t x)
    (hV : VerifiedBelow (2 ^ H0)) (hx : 2 < x)
    (hslack : Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2 ≤ (eps : ℝ) / 10 ^ 18)
    {H s : ℕ} {i : Fin t} (hH : cv.v i < 2 ^ H)
    (f : Array ℕ)
    (hf_bound : ∀ u < s, ∑ j ∈ range u, cv.k (cv.shift i j) ≤ f.getD u 0)
    (init : ℕ) (hinit : ∑ j ∈ range s, cv.k (cv.shift i j) ≤ init) :
    ∑ j ∈ range s, cv.k (cv.shift i j) ≤
      caps.foldl (fun acc c =>
        if 1 ≤ c.r ∧ c.r ≤ s then
          let idx := s - c.r
          let fi := f.getD idx 0
          let y := scaledHeightNumEps eps H idx fi
          if y ≤ capScale * (c.N : ℤ) then min acc (fi + c.B) else acc
        else acc) init := by
  induction caps generalizing init with
  | nil => exact hinit
  | cons c cs ih =>
    have hc_val : c.Valid := hvalid c (List.mem_cons_self ..)
    have hcs_val : ∀ c' ∈ cs, c'.Valid := fun c' hc' => hvalid c' (List.mem_cons_of_mem c hc')
    simp only [List.foldl_cons]
    apply ih hcs_val
    split_ifs with hr hy
    · refine le_min hinit ?_
      have hidx_lt : s - c.r < s := by omega
      have hSi := hf_bound (s - c.r) hidx_lt
      have hxH := cv.arc_xHeight_le_gen hV hx hslack hH (s - c.r)
      have hxH_y : xHeight (cv.v (cv.shift i (s - c.r))) ≤
          (scaledHeightNumEps eps H (s - c.r) (f.getD (s - c.r) 0) : ℝ) / (capScale : ℝ) := by
        unfold scaledHeightNumEps capScale capSlope
        have hSiR : (∑ u ∈ range (s - c.r), cv.k (cv.shift i u) : ℝ) ≤
            (f.getD (s - c.r) 0 : ℝ) := by exact_mod_cast hSi
        push_cast
        have hdiv : ((H : ℝ) - ((s - c.r : ℕ) : ℝ) +
            584962500721156182 * (f.getD (s - c.r) 0 : ℝ) / 10 ^ 18 +
            (eps : ℝ) * ((s - c.r : ℕ) : ℝ) / 10 ^ 18) =
            (10 ^ 18 * ((H : ℝ) - ((s - c.r : ℕ) : ℝ)) +
              584962500721156182 * (f.getD (s - c.r) 0 : ℝ) +
              (eps : ℝ) * ((s - c.r : ℕ) : ℝ)) / 10 ^ 18 := by
          field_simp
        linarith
      have hyR : (scaledHeightNumEps eps H (s - c.r) (f.getD (s - c.r) 0) : ℝ) / (capScale : ℝ) ≤
          (c.N : ℝ) := by
        have hy' : (scaledHeightNumEps eps H (s - c.r) (f.getD (s - c.r) 0) : ℝ) ≤
            (capScale : ℝ) * (c.N : ℝ) := by exact_mod_cast hy
        unfold capScale at hy' ⊢
        push_cast at hy' ⊢
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hv_lt : cv.v (cv.shift i (s - c.r)) < 2 ^ c.N :=
        (odd_lt_two_pow_iff_xHeight_le (cv.valley_odd _)).mpr (hxH_y.trans hyR)
      have hcapB : ∑ u ∈ range c.r, cv.k (cv.shift (cv.shift i (s - c.r)) u) ≤ c.B := by
        rw [cv.arc_oddSteps_eq]
        exact hc_val _ (cv.valley_odd _) hv_lt
      have hsplit : ∑ j ∈ range s, cv.k (cv.shift i j) =
          ∑ j ∈ range (s - c.r), cv.k (cv.shift i j) +
            ∑ u ∈ range c.r, cv.k (cv.shift (cv.shift i (s - c.r)) u) := by
        have hsr : s = (s - c.r) + c.r := by omega
        conv_lhs => rw [hsr, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun u _ => ?_
        congr 1; ext; simp only [CycleValleys.shift]
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hsplit]
      exact Nat.add_le_add hSi hcapB
    · exact hinit
    · exact hinit

/-- **Soundness of `capacityEps`**: under `VerifiedBelow (2 ^ H0)`, leg slack `eps / 10^18`,
and valid `caps`, every arc of `s ≤ limit` legs starting at a valley `< 2^H` has at most
`(capacityEps eps caps H limit).getD s 0` odd steps. -/
theorem capacityEps_arc_bound {H0 eps : ℕ} {caps : List RiseCap} (hvalid : ∀ c ∈ caps, c.Valid)
    {t x : ℕ} (cv : CycleValleys t x) (hV : VerifiedBelow (2 ^ H0)) (hx : 2 < x)
    (hslack : Real.log (1 + (2 / 3 : ℝ) / 2 ^ H0) / Real.log 2 ≤ (eps : ℝ) / 10 ^ 18)
    {H limit s : ℕ} {i : Fin t} (hH : cv.v i < 2 ^ H) (hs : s ≤ limit) :
    ∑ u ∈ range s, cv.k (cv.shift i u) ≤ (capacityEps eps caps H limit).getD s 0 := by
  suffices hraw : ∀ u ≤ limit,
      ∑ j ∈ range u, cv.k (cv.shift i j) ≤ (capacityRawEps eps caps H limit).getD u 0 by
    have h1 := hraw s hs
    have h2 := le_prefixMaxList_getD 0 (capacityRawEps eps caps H limit).toList s
    rw [toList_getD_eq] at h2
    unfold capacityEps
    rw [toArray_getD_eq]
    exact h1.trans h2
  have hstep : ∀ rem (f : Array ℕ), rem ≤ limit → f.size = limit - rem + 1 →
      (∀ u < f.size, ∑ j ∈ range u, cv.k (cv.shift i j) ≤ f.getD u 0) →
      ∀ u ≤ limit, ∑ j ∈ range u, cv.k (cv.shift i j) ≤
        (capacityRawAuxEps eps caps H limit rem f).getD u 0 := by
    intro rem
    induction rem with
    | zero =>
      intro f _ hf hfb u hu
      simp only [capacityRawAuxEps]
      exact hfb u (by omega)
    | succ rem ih =>
      intro f hrem hf hfb u hu
      simp only [capacityRawAuxEps, withEvalNat_eq, fastMin_eq]
      let s_cur := limit - rem
      have hs_pos : 1 ≤ s_cur := by omega
      have hs_sz : f.size = s_cur := by omega
      let i1 := s_cur - 1
      have hi1_lt : i1 < f.size := by omega
      have hSi1 := hfb i1 hi1_lt
      have hxH1 := cv.arc_xHeight_le_gen hV hx hslack hH i1
      have hxH1_y : xHeight (cv.v (cv.shift i i1)) ≤
          (scaledHeightNumEps eps H i1 (f.getD i1 0) : ℝ) / (capScale : ℝ) := by
        unfold scaledHeightNumEps capScale capSlope
        have hSiR : (∑ u ∈ range i1, cv.k (cv.shift i u) : ℝ) ≤ (f.getD i1 0 : ℝ) := by
          exact_mod_cast hSi1
        push_cast
        have hdiv : ((H : ℝ) - (i1 : ℝ) +
            584962500721156182 * (f.getD i1 0 : ℝ) / 10 ^ 18 +
            (eps : ℝ) * (i1 : ℝ) / 10 ^ 18) =
            (10 ^ 18 * ((H : ℝ) - (i1 : ℝ)) +
              584962500721156182 * (f.getD i1 0 : ℝ) +
              (eps : ℝ) * (i1 : ℝ)) / 10 ^ 18 := by
          field_simp
        linarith
      have hki1_xH : (cv.k (cv.shift i i1) : ℝ) ≤ xHeight (cv.v (cv.shift i i1)) := by
        have hsh := (cv.shift_one_leg (cv.shift i i1)).shift
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        unfold xHeight
        rw [le_div_iff₀ hl2]
        have hlog2k : (cv.k (cv.shift i i1) : ℝ) * Real.log 2 =
            Real.log ((2 : ℝ) ^ cv.k (cv.shift i i1)) := by rw [Real.log_pow]
        rw [hlog2k]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hsh)
      have hki1_Z : (cv.k (cv.shift i i1) : ℤ) ≤
          scaledHeightNumEps eps H i1 (f.getD i1 0) / capScale := by
        have hR : (cv.k (cv.shift i i1) : ℝ) * (capScale : ℝ) ≤
            (scaledHeightNumEps eps H i1 (f.getD i1 0) : ℝ) := by
          unfold capScale at hxH1_y ⊢
          push_cast at hxH1_y ⊢
          have := hki1_xH.trans hxH1_y
          rwa [le_div_iff₀ (by positivity)] at this
        have hZ : (cv.k (cv.shift i i1) : ℤ) * capScale ≤
            scaledHeightNumEps eps H i1 (f.getD i1 0) := by exact_mod_cast hR
        exact Int.le_ediv_of_mul_le (by decide : (0 : ℤ) < capScale) hZ
      have hki1_nat : cv.k (cv.shift i i1) ≤
          (scaledHeightNumEps eps H i1 (f.getD i1 0) / capScale).toNat := by
        omega
      have hcand1 : ∑ j ∈ range s_cur, cv.k (cv.shift i j) ≤
          f.getD i1 0 + (scaledHeightNumEps eps H i1 (f.getD i1 0) / capScale).toNat := by
        have hsc : s_cur = i1 + 1 := by omega
        rw [hsc, Finset.sum_range_succ]
        exact Nat.add_le_add hSi1 hki1_nat
      have hbest := foldl_riseCap_sound_eps hvalid cv hV hx hslack hH f
        (fun u' hu' => hfb u' (by omega)) _ hcand1
      set best := caps.foldl (fun acc c =>
        if 1 ≤ c.r ∧ c.r ≤ s_cur then
          let idx := s_cur - c.r
          let fi := f.getD idx 0
          let y := scaledHeightNumEps eps H idx fi
          if y ≤ capScale * (c.N : ℤ) then min acc (fi + c.B) else acc
        else acc)
        (f.getD i1 0 + (scaledHeightNumEps eps H i1 (f.getD i1 0) / capScale).toNat)
      refine ih (f.push best) (by omega) (by rw [Array.size_push]; omega) ?_ u hu
      intro w hw
      rw [Array.size_push] at hw
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hw) with hlt | rfl
      · rw [push_getD_lt f best w hlt]
        exact hfb w hlt
      · rw [push_getD_eq f best, hs_sz]
        exact hbest
  exact hstep limit #[0] le_rfl (by simp) (fun u hu => by
    have : u = 0 := by simp at hu; omega
    subst this; simp)

end MCycles
end Collatz
