import Collatz.Cycles

/-!
# In-Kernel 2-Rise and 3-Rise Upper-Bound Certificates (`Claim C07`)

This module formalizes the odd-rise map `riseStep`, cumulative odd-step count `riseSum`, and
upper-bound predicate `RiseCap.Valid r N B` (connecting directly to `Collatz.T₁`), together with
two verified in-kernel (`decide +kernel`) 2-adic certificate engines:

1. **2-Rise Engine (`r = 2`)**: 2-adic inverse stepping modulo `2^(N + 64)` with 64-bit critical
   window borrow filtering and zero-carry 32-bit-lane GMP SWAR parallel fragment detection.
2. **3-Rise Engine (`r = 3`)**: Single-join (`H = 1`) 2-adic meet-in-the-middle congruence filter
   using pure-`List` 4-bit radix sorting and certified two-pointer linear sorted scanning.

All certificates are verified purely inside Lean's kernel via `decide +kernel` using only standard
Lean axioms.
-/

namespace Collatz.RiseCaps

open Collatz Collatz.Cycles

/-! ## Part 1: 2-Adic Valuation `ctz`, `riseStep`, `riseSum`, and `T₁` Orbit Equivalence -/

/-- Count of trailing binary zeros (`2`-adic valuation `v₂ x`, returning `0` at `0`). -/
def ctz (x : ℕ) : ℕ :=
  if h : 0 < x ∧ x % 2 = 0 then
    have : x / 2 < x := Nat.div_lt_self h.1 (by decide)
    ctz (x / 2) + 1
  else 0

lemma ctz_of_odd {x : ℕ} (ho : x % 2 = 1) : ctz x = 0 := by
  unfold ctz
  split_ifs with h
  · omega
  · rfl

lemma ctz_of_even {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) : ctz x = ctz (x / 2) + 1 := by
  conv_lhs => unfold ctz
  simp [hx, he]

lemma two_pow_ctz_dvd (x : ℕ) : 2 ^ ctz x ∣ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : 0 < x ∧ x % 2 = 0
    · rw [ctz_of_even h.1 h.2, Nat.pow_succ]
      obtain ⟨m, hm⟩ := ih (x / 2) (Nat.div_lt_self h.1 (by decide))
      refine ⟨m, ?_⟩
      have hx2 : x = 2 * (x / 2) := by omega
      calc x = 2 * (x / 2) := hx2
        _ = 2 * (2 ^ ctz (x / 2) * m) := congrArg (2 * ·) hm
        _ = 2 ^ ctz (x / 2) * 2 * m := by ring
    · have hc : ctz x = 0 := by unfold ctz; simp [h]
      rw [hc, pow_zero]
      exact one_dvd x

lemma div_two_pow_ctz_odd {x : ℕ} (hx : 0 < x) : (x / 2 ^ ctz x) % 2 = 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x % 2 = 0
    · rw [ctz_of_even hx he, pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (x / 2) (Nat.div_lt_self hx (by decide)) (by omega)
    · have ho : x % 2 = 1 := by omega
      rw [ctz_of_odd ho, pow_zero, Nat.div_one]
      exact ho

/-- Uniqueness & runtime certificate for `ctz`: if `q` is odd and `2 ^ k * q = x`,
then `ctz x = k` and `x / 2 ^ k = q`. -/
lemma ctz_unique {x k q : ℕ} (hq : q % 2 = 1) (heq : 2 ^ k * q = x) :
    ctz x = k ∧ x / 2 ^ k = q := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, one_mul] at heq
    subst heq
    exact ⟨ctz_of_odd hq, Nat.div_one q⟩
  | succ k ih =>
    have hq_pos : 0 < q := by omega
    have hx_eq : x = 2 * (2 ^ k * q) := by rw [← heq, pow_succ']; ring
    have hx_pos : 0 < x := by
      have : 0 < 2 ^ k * q := Nat.mul_pos (by positivity) hq_pos
      omega
    have hx_even : x % 2 = 0 := by omega
    have hx_div : x / 2 = 2 ^ k * q := by omega
    obtain ⟨hc, hd⟩ := ih (x := x / 2) hx_div.symm
    refine ⟨?_, ?_⟩
    · rw [ctz_of_even hx_pos hx_even, hc]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul, hd]

lemma le_ctz_of_two_pow_dvd {x k : ℕ} (hx : 0 < x) (hdvd : 2 ^ k ∣ x) : k ≤ ctz x := by
  by_contra hlt
  replace hlt : ctz x < k := Nat.lt_of_not_ge hlt
  obtain ⟨m, hm⟩ := hdvd
  have h1 : 2 ^ ctz x * (x / 2 ^ ctz x) = x := Nat.mul_div_cancel' (two_pow_ctz_dvd x)
  have hodd : (x / 2 ^ ctz x) % 2 = 1 := div_two_pow_ctz_odd hx
  have hsplit : k = ctz x + 1 + (k - (ctz x + 1)) := by omega
  rw [hsplit, pow_add, pow_succ, mul_assoc, mul_assoc] at hm
  have heq : 2 ^ ctz x * (x / 2 ^ ctz x) = 2 ^ ctz x * (2 * (2 ^ (k - (ctz x + 1)) * m)) :=
    h1.trans hm
  have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ ctz x) heq
  omega

/-- For an odd valley `n`, `riseStep n = (k, n')` returns the odd-run length `k = ctz (n + 1)`
and the next odd valley `n'` reached after `k` odd steps and `ctz (T₁^[k] n)` even steps of `T₁`. -/
def riseStep (n : ℕ) : ℕ × ℕ :=
  let k := ctz (n + 1)
  let peak := 3 ^ k * ((n + 1) / 2 ^ k) - 1
  (k, peak / 2 ^ ctz peak)

/-- Sum of the first `r` odd-rise lengths starting from `n`. -/
def riseSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, n =>
    let s := riseStep n
    s.1 + riseSum r s.2

/-- `RiseCap.Valid r N B` holds when every positive odd integer `n < 2 ^ N` has at most `B`
odd `T₁` steps across its first `r` rises. -/
def RiseCap.Valid (r N B : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N → riseSum r n ≤ B

lemma three_pow_odd (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ]; omega

lemma iterate_T₁_rise : ∀ {i n : ℕ}, 2 ^ i ∣ (n + 1) →
    T₁^[i] n + 1 = 3 ^ i * ((n + 1) / 2 ^ i) ∧ (∀ j < i, (T₁^[j] n) % 2 = 1)
  | 0, n, _ => ⟨by simp, fun _ hj => by omega⟩
  | i + 1, n, hdvd => by
    have hdvd_i : 2 ^ i ∣ (n + 1) := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ i)) hdvd
    obtain ⟨hval, hodd_prev⟩ := iterate_T₁_rise hdvd_i
    obtain ⟨m, hm⟩ := hdvd
    have hdiv_i : (n + 1) / 2 ^ i = 2 * m := by
      rw [hm, pow_succ, mul_assoc]
      exact Nat.mul_div_cancel_left (2 * m) (by positivity)
    have hcur_odd : (T₁^[i] n) % 2 = 1 := by
      have : T₁^[i] n + 1 = 2 * (3 ^ i * m) := by rw [hval, hdiv_i]; ring
      generalize 3 ^ i * m = km at this
      omega
    refine ⟨?_, fun j hj => ?_⟩
    · rw [Function.iterate_succ_apply', T₁_odd hcur_odd]
      have hdiv_s : (n + 1) / 2 ^ (i + 1) = m := by
        rw [hm]; exact Nat.mul_div_cancel_left m (by positivity)
      rw [hdiv_s, pow_succ]
      have h3 : 3 * T₁^[i] n + 3 = 2 * (3 ^ i * 3 * m) := by
        calc 3 * T₁^[i] n + 3 = 3 * (T₁^[i] n + 1) := by ring
          _ = 3 * (3 ^ i * (2 * m)) := by rw [hval, hdiv_i]
          _ = 2 * (3 ^ i * 3 * m) := by ring
      generalize 3 ^ i * 3 * m = km at h3 ⊢
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hodd_prev j hlt
      · exact hcur_odd

lemma iterate_T₁_fall : ∀ {d p : ℕ}, 2 ^ d ∣ p →
    T₁^[d] p = p / 2 ^ d ∧ (∀ j < d, (T₁^[j] p) % 2 = 0)
  | 0, p, _ => ⟨by simp, fun _ hj => by omega⟩
  | d + 1, p, hdvd => by
    have hdvd_d : 2 ^ d ∣ p := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ d)) hdvd
    obtain ⟨hval, hev_prev⟩ := iterate_T₁_fall hdvd_d
    obtain ⟨m, hm⟩ := hdvd
    have hcur_even : (T₁^[d] p) % 2 = 0 := by
      rw [hval, hm, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      omega
    refine ⟨?_, fun j hj => ?_⟩
    · rw [Function.iterate_succ_apply', T₁_even hcur_even, hval, pow_succ, ← Nat.div_div_eq_div_mul]
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hev_prev j hlt
      · exact hcur_even

/-- Exact `T₁`-orbit specification of `riseStep`: starting at an odd valley `n`, `T₁` takes
`k > 0` consecutive odd steps to an even peak, followed by `d > 0` consecutive even steps to the
next odd valley `n' = (riseStep n).2`. -/
theorem riseStep_spec {n : ℕ} (hn : n % 2 = 1) :
    let k := (riseStep n).1
    let n' := (riseStep n).2
    let d := ctz (T₁^[k] n)
    0 < k ∧ 0 < d ∧ n' % 2 = 1 ∧
      (∀ i < k, (T₁^[i] n) % 2 = 1) ∧
      (∀ j < d, (T₁^[k + j] n) % 2 = 0) ∧
      T₁^[k + d] n = n' := by
  dsimp only [riseStep]
  set k := ctz (n + 1)
  have hk_pos : 0 < k := by
    have : 2 ^ 1 ∣ (n + 1) := ⟨(n + 1) / 2, by omega⟩
    have := le_ctz_of_two_pow_dvd (by omega) this
    omega
  obtain ⟨hrise, hodd_i⟩ := iterate_T₁_rise (two_pow_ctz_dvd (n + 1))
  set q := (n + 1) / 2 ^ k
  change T₁^[k] n + 1 = 3 ^ k * q at hrise
  have hq_odd : q % 2 = 1 := div_two_pow_ctz_odd (by omega)
  have h3_odd : 3 ^ k % 2 = 1 := three_pow_odd k
  have h3q_odd : (3 ^ k * q) % 2 = 1 := by rw [Nat.mul_mod, h3_odd, hq_odd]
  have h3q_ge : 3 ≤ 3 ^ k * q := by
    have hk1 : 3 ^ 1 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk_pos
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hq_odd
    nlinarith
  set peak := 3 ^ k * q - 1
  have hpeak_eq : T₁^[k] n = peak := by dsimp only [peak]; omega
  have hpeak_pos : 0 < peak := by dsimp only [peak]; omega
  have hpeak_even : peak % 2 = 0 := by dsimp only [peak]; omega
  rw [hpeak_eq]
  set d := ctz peak
  have hd_pos : 0 < d := by
    have : 2 ^ 1 ∣ peak := ⟨peak / 2, by omega⟩
    have := le_ctz_of_two_pow_dvd hpeak_pos this
    omega
  obtain ⟨hfall, heven_j⟩ := iterate_T₁_fall (two_pow_ctz_dvd peak)
  refine ⟨hk_pos, hd_pos, div_two_pow_ctz_odd hpeak_pos, hodd_i, ?_, ?_⟩
  · intro j hj
    rw [Nat.add_comm k j, Function.iterate_add_apply, hpeak_eq]
    exact heven_j j hj
  · rw [Nat.add_comm k d, Function.iterate_add_apply, hpeak_eq]
    exact hfall

theorem riseCap_mono {r N B₁ B₂ : ℕ} (h : RiseCap.Valid r N B₁) (hle : B₁ ≤ B₂) :
    RiseCap.Valid r N B₂ :=
  fun n hn hN => Nat.le_trans (h n hn hN) hle

/-! ## Part 2: Strict Kernel Primitives, Certified `fastReplay`, and 2-Adic Hensel Lifting -/

private lemma nat_land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

private lemma ite_cond_false {α : Sort*} [Decidable (false = true)] (a b : α) :
    (if false = true then a else b) = b := if_neg Bool.noConfusion

private lemma ite_cond_true {α : Sort*} [Decidable (true = true)] (a b : α) :
    (if true = true then a else b) = a := if_pos rfl

private lemma land_mask_eq_mod (x w : ℕ) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 w) 1) = x % 2 ^ w := by
  change x &&& (1 <<< w - 1) = x % 2 ^ w
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma land_one_eq_mod_two (x : ℕ) : Nat.land x 1 = x % 2 :=
  land_mask_eq_mod x 1

/-- Strict call-by-value `Nat` binder for `Bool` computations in Lean's call-by-name kernel.
`Nat.add 1 x` forces `x` to a kernel GMP `nat_lit` before `Nat.casesOn` binds `y`! -/
def bindB (x : ℕ) (f : ℕ → Bool) : Bool :=
  match Nat.add 1 x with
  | 0 => false
  | y + 1 => f y

@[simp] private lemma bindB_eq (x : ℕ) (f : ℕ → Bool) : bindB x f = f x := by
  unfold bindB
  have h : Nat.add 1 x = x + 1 := Nat.add_comm 1 x
  rw [h]

/-- Strict call-by-value `Nat` binder for `Nat` computations in Lean's call-by-name kernel. -/
def bindN (x : ℕ) (f : ℕ → ℕ) : ℕ :=
  match Nat.add 1 x with
  | 0 => 0
  | y + 1 => f y

/-- Strict multi-stride trailing-zero oracle (`1024 / 256 / 64 / 16 / 4 / 1` bit skips),
certified at runtime by `fastReplay` and `scanSwarHits`. -/
def fastCtzAux (m256 m1024 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if Nat.beq x 0 then acc
    else if Nat.beq (Nat.land x 1) 1 then acc
    else if Nat.beq (Nat.land x 15) 0 then
      if Nat.beq (Nat.land x 18446744073709551615) 0 then
        if Nat.beq (Nat.land x m256) 0 then
          if Nat.beq (Nat.land x m1024) 0 then
            bindN (Nat.shiftRight x 1024) fun x' =>
            bindN (Nat.add acc 1024) fun acc' =>
            fastCtzAux m256 m1024 fuel x' acc'
          else
            bindN (Nat.shiftRight x 256) fun x' =>
            bindN (Nat.add acc 256) fun acc' =>
            fastCtzAux m256 m1024 fuel x' acc'
        else
          bindN (Nat.shiftRight x 64) fun x' =>
          bindN (Nat.add acc 64) fun acc' =>
          fastCtzAux m256 m1024 fuel x' acc'
      else if Nat.beq (Nat.land x 65535) 0 then
        bindN (Nat.shiftRight x 16) fun x' =>
        bindN (Nat.add acc 16) fun acc' =>
        fastCtzAux m256 m1024 fuel x' acc'
      else
        bindN (Nat.shiftRight x 4) fun x' =>
        bindN (Nat.add acc 4) fun acc' =>
        fastCtzAux m256 m1024 fuel x' acc'
    else
      bindN (Nat.shiftRight x 1) fun x' =>
      bindN (Nat.add acc 1) fun acc' =>
      fastCtzAux m256 m1024 fuel x' acc'

def fastCtz (fuel x : ℕ) : ℕ :=
  if Nat.beq x 0 then 0
  else if Nat.beq (Nat.land x 1) 1 then 0
  else
    bindN (Nat.sub (Nat.shiftLeft 1 256) 1) fun m256 =>
    bindN (Nat.sub (Nat.shiftLeft 1 1024) 1) fun m1024 =>
    fastCtzAux m256 m1024 fuel x 0

/-- Certified `r`-rise evaluator checking `riseSum r n ≤ remB` (skipping `3^k` on the final rise). -/
def fastReplay (ctzFuel : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | 1, remB, n =>
    bindB (Nat.add n 1) fun np1 =>
    bindB (fastCtz ctzFuel np1) fun k =>
    bindB (Nat.shiftRight np1 k) fun q =>
      Nat.beq (Nat.land q 1) 1 && Nat.beq (Nat.shiftLeft q k) np1 && Nat.ble k remB
  | r' + 2, remB, n =>
    bindB (Nat.add n 1) fun np1 =>
    bindB (fastCtz ctzFuel np1) fun k =>
    bindB (Nat.shiftRight np1 k) fun q =>
      Nat.beq (Nat.land q 1) 1 && Nat.beq (Nat.shiftLeft q k) np1 && Nat.ble k remB &&
      bindB (Nat.sub (Nat.mul (Nat.pow 3 k) q) 1) fun peak =>
      bindB (fastCtz ctzFuel peak) fun d =>
      bindB (Nat.shiftRight peak d) fun n' =>
        Nat.ble 1 peak && Nat.beq (Nat.land n' 1) 1 && Nat.beq (Nat.shiftLeft n' d) peak &&
        fastReplay ctzFuel (r' + 1) (Nat.sub remB k) n'

lemma fastReplay_sound (ctzFuel : ℕ) : ∀ (r remB n : ℕ),
    fastReplay ctzFuel r remB n = true → riseSum r n ≤ remB
  | 0, _, _, _ => by simp [riseSum]
  | 1, remB, n, h => by
    simp only [fastReplay, bindB_eq, Bool.and_eq_true] at h
    rcases h with ⟨⟨hq_odd, hqk⟩, hk_le⟩
    have hq1 : ((n + 1) >>> fastCtz ctzFuel (n + 1)) % 2 = 1 := by
      rw [← land_one_eq_mod_two]; exact Nat.eq_of_beq_eq_true hq_odd
    have hmul : 2 ^ fastCtz ctzFuel (n + 1) * ((n + 1) >>> fastCtz ctzFuel (n + 1)) = n + 1 := by
      have := Nat.eq_of_beq_eq_true hqk
      rw [nat_shl_eq, Nat.shiftLeft_eq, mul_comm] at this
      exact this
    have hctz := (ctz_unique hq1 hmul).1
    simp only [riseSum, riseStep, Nat.add_zero]
    rw [hctz]
    exact Nat.le_of_ble_eq_true hk_le
  | r' + 2, remB, n, h => by
    simp only [fastReplay, bindB_eq, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hq_odd, hqk⟩, hk_le⟩, ⟨⟨⟨_, hn'_odd⟩, hn'd⟩, hrec⟩⟩
    set k := fastCtz ctzFuel (Nat.add n 1)
    set q := Nat.shiftRight (Nat.add n 1) k
    have hq1 : q % 2 = 1 := by
      rw [← land_one_eq_mod_two]; exact Nat.eq_of_beq_eq_true hq_odd
    have hmul : 2 ^ k * q = n + 1 := by
      have := Nat.eq_of_beq_eq_true hqk
      rw [nat_shl_eq, Nat.shiftLeft_eq, mul_comm, nat_add_eq] at this
      exact this
    obtain ⟨hctz_k, hdiv_k⟩ := ctz_unique hq1 hmul
    set peak := Nat.sub (Nat.mul (Nat.pow 3 k) q) 1
    set d := fastCtz ctzFuel peak
    set n' := Nat.shiftRight peak d
    have hn'1 : n' % 2 = 1 := by
      rw [← land_one_eq_mod_two]; exact Nat.eq_of_beq_eq_true hn'_odd
    have hmul_p : 2 ^ d * n' = peak := by
      have := Nat.eq_of_beq_eq_true hn'd
      rw [nat_shl_eq, Nat.shiftLeft_eq, mul_comm] at this
      exact this
    obtain ⟨hctz_d, hdiv_d⟩ := ctz_unique hn'1 hmul_p
    have hstep : riseStep n = (k, n') := by
      unfold riseStep
      dsimp only
      rw [hctz_k, hdiv_k]
      have hp_eq : 3 ^ k * q - 1 = peak := rfl
      rw [hp_eq, hctz_d, hdiv_d]
    have hk_le' : k ≤ remB := Nat.le_of_ble_eq_true hk_le
    have ih := fastReplay_sound ctzFuel (r' + 1) (remB - k) n' hrec
    change (riseStep n).1 + riseSum (r' + 1) (riseStep n).2 ≤ remB
    rw [hstep]
    dsimp only
    omega

/-- Hensel / Newton 2-adic lifting oracle for `3⁻¹ mod 2^P`. -/
def henselStep (maskP x : ℕ) : ℕ :=
  match Nat.add 1 x with
  | 0 => 0
  | xv + 1 =>
    match Nat.add 1 (Nat.land (Nat.mul 3 xv) maskP) with
    | 0 => 0
    | prod + 1 =>
      Nat.land (Nat.mul xv (Nat.sub (Nat.add maskP 3) prod)) maskP

def henselLoop : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, maskP, x =>
    match Nat.add 1 (henselStep maskP x) with
    | 0 => 0
    | x' + 1 => henselLoop k maskP x'

/-- Binary modular exponentiation oracle modulo `2^P` (`maskP = 2^P - 1`). -/
def modPowMask : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, maskP, base, exp, acc =>
    if Nat.beq exp 0 then acc
    else
      match Nat.add 1 base, Nat.add 1 acc with
      | b + 1, a + 1 =>
        let acc' := if Nat.beq (Nat.land exp 1) 1 then Nat.land (Nat.mul a b) maskP else a
        let base' := Nat.land (Nat.mul b b) maskP
        match Nat.add 1 base', Nat.add 1 acc' with
        | b' + 1, a' + 1 => modPowMask fuel maskP b' (Nat.shiftRight exp 1) a'
        | _, _ => 0
      | _, _ => 0

/-- Computes `3^(-S) mod 2^P` inside the kernel in `< 40` multiplications (certified at runtime). -/
def invPow3Oracle (S P : ℕ) : ℕ :=
  match Nat.add 1 (Nat.sub (Nat.shiftLeft 1 P) 1) with
  | 0 => 0
  | maskP + 1 =>
    match Nat.add 1 (henselLoop 20 maskP 3) with
    | 0 => 0
    | inv3 + 1 => modPowMask 32 maskP inv3 S 1

/-! ## Part 3: Modular Congruence & Zero-Carry 32-Bit Lane SWAR Lemmas -/

lemma mul_inv_mod_cancel {c A X Y M P_mod : ℕ} (hdvd : M ∣ P_mod)
    (hinv : (A * c) % P_mod = 1) (hcong : (A * X + Y) % M = 1 % M) :
    (X + Y * c) % M = c % M := by
  have hinvM : (A * c) % M = 1 % M := by
    rw [← Nat.mod_mod_of_dvd (A * c) hdvd, hinv]
  have h1 : (c * (A * X + Y)) % M = c % M := by
    rw [Nat.mul_mod, hcong, ← Nat.mul_mod, mul_one]
  have h2 : c * (A * X + Y) = (A * c) * X + Y * c := by ring
  rw [h2, Nat.add_mod, Nat.mul_mod (A * c) X, hinvM, ← Nat.mul_mod, one_mul, ← Nat.add_mod] at h1
  exact h1

lemma div_mod_eq_mod_mul_div (X S MW : ℕ) (hS : 0 < S) (hMW : 0 < MW) :
    (X / S) % MW = (X % (S * MW)) / S := by
  have hlt : (X % (S * MW)) / S < MW := Nat.div_lt_of_lt_mul (Nat.mod_lt X (Nat.mul_pos hS hMW))
  conv_lhs => rw [← Nat.div_add_mod X (S * MW)]
  have hsplit : S * MW * (X / (S * MW)) + X % (S * MW) =
      X % (S * MW) + S * (MW * (X / (S * MW))) := by ring
  rw [hsplit, Nat.add_mul_div_left _ _ hS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma window_borrow_r2 {m₁ z c A W : ℕ} (hm : m₁ < 2 ^ A)
    (hcong : (m₁ + z) % 2 ^ (A + W) = c % 2 ^ (A + W)) :
    m₁ = (c % 2 ^ A + 2 ^ A - z % 2 ^ A) % 2 ^ A ∧
      ((c / 2 ^ A) % 2 ^ W + 2 ^ W - (z / 2 ^ A) % 2 ^ W) % 2 ^ W ≤ 1 := by
  set S := 2 ^ A
  set MW := 2 ^ W
  have hS : 0 < S := by positivity
  have hMW : 0 < MW := by positivity
  have hpow : 2 ^ (A + W) = S * MW := Nat.pow_add 2 A W
  rw [hpow] at hcong
  refine ⟨?_, ?_⟩
  · have hmodS : (m₁ + z) % S = c % S := by
      have hdvd : S ∣ S * MW := dvd_mul_right S MW
      rw [← Nat.mod_mod_of_dvd (m₁ + z) hdvd, hcong, Nat.mod_mod_of_dvd c hdvd]
    rw [Nat.add_mod, Nat.mod_eq_of_lt hm] at hmodS
    set rz := z % S
    set rc := c % S
    have hrz : rz < S := Nat.mod_lt z hS
    have hrc : rc < S := Nat.mod_lt c hS
    by_cases hsum : m₁ + rz < S
    · rw [Nat.mod_eq_of_lt hsum] at hmodS
      have hsub : rc + S - rz = m₁ + S := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    · have hsum2 : m₁ + rz < S + S := by omega
      have hmod2 : (m₁ + rz) % S = m₁ + rz - S := by
        conv_lhs => rw [show m₁ + rz = (m₁ + rz - S) + S * 1 by omega]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2] at hmodS
      have hsub : rc + S - rz = m₁ := by omega
      rw [hsub, Nat.mod_eq_of_lt hm]
  · have hdiv : ((m₁ + z) / S) % MW = (c / S) % MW := by
      rw [div_mod_eq_mod_mul_div _ S MW hS hMW, div_mod_eq_mod_mul_div _ S MW hS hMW, hcong]
    have hz_eq : m₁ + z = (m₁ + z % S) + S * (z / S) := by
      have := Nat.div_add_mod z S
      omega
    have hdiv_add : (m₁ + z) / S = (m₁ + z % S) / S + z / S := by
      rw [hz_eq, Nat.add_mul_div_left _ _ hS]
    set carry := (m₁ + z % S) / S
    have hcarry : carry ≤ 1 := by
      have hrz : z % S < S := Nat.mod_lt z hS
      have hlt2 : m₁ + z % S < S * 2 := by omega
      have := Nat.div_lt_of_lt_mul hlt2
      omega
    rw [hdiv_add, Nat.add_comm carry, Nat.add_mod] at hdiv
    set g := (z / S) % MW
    set h := (c / S) % MW
    have hg : g < MW := Nat.mod_lt _ hMW
    have hh : h < MW := Nat.mod_lt _ hMW
    rcases (by generalize carry = cv at hcarry ⊢; omega : carry = 0 ∨ carry = 1) with hc0 | hc1
    · rw [hc0, Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hg] at hdiv
      rw [← hdiv, Nat.add_sub_cancel_left, Nat.mod_self]
      omega
    · rw [hc1] at hdiv
      by_cases hMW1 : MW = 1
      · rw [hMW1]; omega
      · have h1lt : 1 < MW := Nat.lt_of_le_of_ne hMW (Ne.symm hMW1)
        have h1mod : 1 % MW = 1 := Nat.mod_eq_of_lt h1lt
        rw [h1mod] at hdiv
        by_cases hg1 : g + 1 < MW
        · rw [Nat.mod_eq_of_lt hg1] at hdiv
          have : h + MW - g = 1 + MW := by omega
          rw [this, Nat.add_mod_right, h1mod]
        · have hg_top : g + 1 = MW := by omega
          rw [hg_top, Nat.mod_self] at hdiv
          have : h + MW - g = 1 := by omega
          rw [this, h1mod]

/-- Zero-carry 32-bit lane addition theorem. -/
lemma no_carry_add_lanes : ∀ (m A B : ℕ),
    (∀ i : ℕ, (A / 2 ^ (32 * i)) % 2 ^ 32 + (B / 2 ^ (32 * i)) % 2 ^ 32 < 2 ^ 32) →
    ((A + B) / 2 ^ (32 * m)) % 2 ^ 32 =
      (A / 2 ^ (32 * m)) % 2 ^ 32 + (B / 2 ^ (32 * m)) % 2 ^ 32
  | 0, A, B, hno => by
    simpa using Nat.add_mod_of_add_mod_lt (hno 0)
  | m + 1, A, B, hno => by
    have h0 := hno 0
    simp only [Nat.mul_zero, pow_zero, Nat.div_one] at h0
    have hdiv0 : (A + B) / 2 ^ 32 = A / 2 ^ 32 + B / 2 ^ 32 := by
      have hA := Nat.div_add_mod A (2 ^ 32)
      have hB := Nat.div_add_mod B (2 ^ 32)
      omega
    have hshift : ∀ X i, (X / 2 ^ 32) / 2 ^ (32 * i) = X / 2 ^ (32 * (i + 1)) := by
      intro X i
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      congr 2
      omega
    rw [← hshift (A + B) m, hdiv0, ← hshift A m, ← hshift B m]
    exact no_carry_add_lanes m (A / 2 ^ 32) (B / 2 ^ 32) fun i => by
      rw [hshift A i, hshift B i]
      exact hno (i + 1)

def rep32 : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (Nat.shiftLeft (rep32 k) 32) 1

def mask31 (k : ℕ) : ℕ := Nat.mul 2147483647 (rep32 k)
def carry31 (k : ℕ) : ℕ := Nat.mul 2147483648 (rep32 k)

lemma mul_rep32_lane (c : ℕ) (hc : c < 2 ^ 32) : ∀ (k i : ℕ),
    ((c * rep32 k) / 2 ^ (32 * i)) % 2 ^ 32 = if i < k then c else 0
  | 0, _ => by simp [rep32]
  | k + 1, 0 => by
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte]
    unfold rep32
    simp only [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq]
    have : c * (rep32 k * 2 ^ 32 + 1) = c + 2 ^ 32 * (c * rep32 k) := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  | k + 1, i + 1 => by
    have hstep : (c * rep32 (k + 1)) / 2 ^ 32 = c * rep32 k := by
      dsimp only [rep32]
      simp only [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq]
      have : c * (rep32 k * 2 ^ 32 + 1) = c + 2 ^ 32 * (c * rep32 k) := by ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hc, zero_add]
    have hdiv : (c * rep32 (k + 1)) / 2 ^ (32 * (i + 1)) =
        ((c * rep32 (k + 1)) / 2 ^ 32) / 2 ^ (32 * i) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
      congr 2; omega
    rw [hdiv, hstep, mul_rep32_lane c hc k i]
    simp only [Nat.succ_lt_succ_iff]

lemma testBit_lane_bit (X m b : ℕ) (hb : b < 32) :
    Nat.testBit X (32 * m + b) = Nat.testBit ((X / 2 ^ (32 * m)) % 2 ^ 32) b := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.add_comm (32 * m) b]

lemma testBit_lane31 (X m : ℕ) :
    Nat.testBit X (32 * m + 31) = decide (2 ^ 31 ≤ (X / 2 ^ (32 * m)) % 2 ^ 32) := by
  rw [testBit_lane_bit X m 31 (by decide), Nat.testBit_eq_decide_div_mod_eq]
  set v := (X / 2 ^ (32 * m)) % 2 ^ 32
  have hv : v < 2 ^ 32 := Nat.mod_lt _ (by positivity)
  by_cases hge : 2 ^ 31 ≤ v
  · rw [decide_eq_true (by omega), decide_eq_true hge]
  · rw [decide_eq_false (by omega), decide_eq_false hge]

lemma swar_detect_bit {c k m p : ℕ} (hm : m < k) (hp : p < 2 ^ 31)
    (hmatch : (c / 2 ^ (32 * m)) % 2 ^ 31 = p) :
    let cm := Nat.land c (mask31 k)
    let y := Nat.add (Nat.xor cm (Nat.mul p (rep32 k))) (mask31 k)
    let z := Nat.xor (carry31 k) (Nat.land y (carry31 k))
    Nat.testBit z (32 * m + 31) = true := by
  dsimp only
  set B := mask31 k
  set car := carry31 k
  set cm := c &&& B
  set prep := p * rep32 k
  set A := cm ^^^ prep
  have hB_lane : ∀ i, (B / 2 ^ (32 * i)) % 2 ^ 32 = if i < k then 2 ^ 31 - 1 else 0 :=
    mul_rep32_lane (2 ^ 31 - 1) (by decide) k
  have hcar_lane : ∀ i, (car / 2 ^ (32 * i)) % 2 ^ 32 = if i < k then 2 ^ 31 else 0 :=
    mul_rep32_lane (2 ^ 31) (by decide) k
  have hp_lane : ∀ i, (prep / 2 ^ (32 * i)) % 2 ^ 32 = if i < k then p else 0 :=
    mul_rep32_lane p (by omega) k
  have hA_lt : ∀ i, (A / 2 ^ (32 * i)) % 2 ^ 32 < 2 ^ 31 := by
    intro i
    by_contra hge
    replace hge : 2 ^ 31 ≤ (A / 2 ^ (32 * i)) % 2 ^ 32 := Nat.le_of_not_lt hge
    have htb : Nat.testBit A (32 * i + 31) = true := by
      rw [testBit_lane31]; exact decide_eq_true hge
    rw [Nat.testBit_xor] at htb
    have htb_B : Nat.testBit B (32 * i + 31) = false := by
      rw [testBit_lane31, hB_lane i]
      split_ifs <;> decide
    have htb_cm : Nat.testBit cm (32 * i + 31) = false := by
      rw [Nat.testBit_and, htb_B, Bool.and_false]
    have htb_p : Nat.testBit prep (32 * i + 31) = false := by
      rw [testBit_lane31, hp_lane i]
      split_ifs <;> [exact decide_eq_false (by omega); decide]
    rw [htb_cm, htb_p] at htb
    cases htb
  have hno : ∀ i, (A / 2 ^ (32 * i)) % 2 ^ 32 + (B / 2 ^ (32 * i)) % 2 ^ 32 < 2 ^ 32 := by
    intro i
    have h1 := hA_lt i
    have h2 := hB_lane i
    split_ifs at h2 <;> omega
  have hA0 : (A / 2 ^ (32 * m)) % 2 ^ 32 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit]
    by_cases hb32 : 32 ≤ b
    · rw [Nat.testBit_mod_two_pow]
      have : decide (b < 32) = false := decide_eq_false (by omega)
      rw [this, Bool.false_and]
    · by_cases hb31 : b = 31
      · subst hb31
        rw [← testBit_lane_bit A m 31 (by decide), testBit_lane31]
        exact decide_eq_false (Nat.not_le_of_lt (hA_lt m))
      · have hb_lt31 : b < 31 := by omega
        rw [← testBit_lane_bit A m b (by omega), Nat.testBit_xor, Nat.testBit_and]
        have hB_b : Nat.testBit B (32 * m + b) = true := by
          rw [testBit_lane_bit B m b (by omega), hB_lane m, if_pos hm]
          have : (2 ^ 31 - 1 : ℕ) = 2 ^ 31 - 1 := rfl
          rw [Nat.testBit_two_pow_sub_one]
          exact decide_eq_true hb_lt31
        have hc_b : Nat.testBit c (32 * m + b) = Nat.testBit p b := by
          rw [← hmatch, Nat.testBit_mod_two_pow, decide_eq_true hb_lt31, Bool.true_and,
            Nat.testBit_div_two_pow, Nat.add_comm (32 * m) b]
        have hp_b : Nat.testBit prep (32 * m + b) = Nat.testBit p b := by
          rw [testBit_lane_bit prep m b (by omega), hp_lane m, if_pos hm]
        rw [hB_b, Bool.and_true, hc_b, hp_b]
        cases Nat.testBit p b <;> rfl
  have hlane_m : ((A + B) / 2 ^ (32 * m)) % 2 ^ 32 = 2 ^ 31 - 1 := by
    rw [no_carry_add_lanes m A B hno, hA0, hB_lane m, if_pos hm, zero_add]
  have hy_tb : Nat.testBit (A + B) (32 * m + 31) = false := by
    rw [testBit_lane31, hlane_m]
    decide
  have hcar_tb : Nat.testBit car (32 * m + 31) = true := by
    rw [testBit_lane31, hcar_lane m, if_pos hm]
    decide
  change Nat.testBit (car ^^^ ((A + B) &&& car)) (32 * m + 31) = true
  rw [Nat.testBit_xor, Nat.testBit_and, hcar_tb, hy_tb]
  rfl

/-- Certified SWAR hit-bit scanner: requires zero lemmas about `fastCtz`,
and short-circuits `z = 0` before entering structural recursion! -/
def scanSwarHitsAux (ctzFuel : ℕ) : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, z, _ => Nat.beq z 0
  | fuel + 1, z, checkBit =>
    if Nat.beq z 0 then true
    else
      bindB (fastCtz ctzFuel z) fun b =>
        Nat.testBit z b && checkBit b &&
        bindB (Nat.xor z (Nat.shiftLeft 1 b)) fun z' =>
        scanSwarHitsAux ctzFuel fuel z' checkBit

def scanSwarHits (ctzFuel fuel z : ℕ) (checkBit : ℕ → Bool) : Bool :=
  if Nat.beq z 0 then true else scanSwarHitsAux ctzFuel fuel z checkBit

private lemma scanSwarHitsAux_sound (ctzFuel : ℕ) : ∀ (fuel z : ℕ) (checkBit : ℕ → Bool) (idx : ℕ),
    scanSwarHitsAux ctzFuel fuel z checkBit = true → Nat.testBit z idx = true → checkBit idx = true
  | 0, z, _, idx, h, htb => by
    have hz : z = 0 := Nat.eq_of_beq_eq_true h
    subst hz; simp at htb
  | fuel + 1, z, checkBit, idx, h, htb => by
    dsimp only [scanSwarHitsAux] at h
    cases hbeq : Nat.beq z 0
    · rw [hbeq, ite_cond_false] at h
      simp only [bindB_eq, Bool.and_eq_true] at h
      rcases h with ⟨⟨htb_b, hcb⟩, hrec⟩
      set b := fastCtz ctzFuel z
      by_cases heq : idx = b
      · rw [heq]; exact hcb
      · apply scanSwarHitsAux_sound ctzFuel fuel (Nat.xor z (Nat.shiftLeft 1 b)) checkBit idx hrec
        change Nat.testBit (z ^^^ (1 <<< b)) idx = true
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_two_pow]
        have hne : decide (b = idx) = false := decide_eq_false (Ne.symm heq)
        rw [htb, hne]
        rfl
    · have hz : z = 0 := Nat.eq_of_beq_eq_true hbeq
      subst hz; simp at htb

lemma scanSwarHits_sound (ctzFuel fuel z : ℕ) (checkBit : ℕ → Bool) (idx : ℕ)
    (h : scanSwarHits ctzFuel fuel z checkBit = true) (htb : Nat.testBit z idx = true) :
    checkBit idx = true := by
  unfold scanSwarHits at h
  cases hbeq : Nat.beq z 0
  · rw [hbeq, ite_cond_false] at h
    exact scanSwarHitsAux_sound ctzFuel fuel z checkBit idx h htb
  · have hz : z = 0 := Nat.eq_of_beq_eq_true hbeq
    subst hz; simp at htb

/-! ## Part 4: Verified 2-Rise (`r = 2`) Certificate Engine -/

def testCandR2 (ctzFuel B a A c l : ℕ) : Bool :=
  if Nat.beq A 0 then
    fastReplay ctzFuel 2 B (Nat.sub (Nat.shiftLeft 1 a) 1)
  else
    bindB (Nat.sub (Nat.shiftLeft 1 A) 1) fun maskA =>
    bindB (if Nat.beq l 0 then Nat.land c maskA
           else Nat.land (Nat.sub (Nat.add (Nat.land c maskA) (Nat.shiftLeft 1 A))
             (Nat.land (Nat.shiftLeft c l) maskA)) maskA) fun u =>
      fastReplay ctzFuel 2 B (Nat.sub (Nat.shiftLeft u a) 1)

def checkSmallL_R2 (ctzFuel B t a A c lim0 c_win h : ℕ) : ℕ → Bool
  | 0 => true
  | l + 1 =>
    let lv := Nat.add l 1
    let w := if Nat.ble 64 (Nat.add t lv) then 64 else Nat.add t lv
    let mw := Nat.sub (Nat.shiftLeft 1 w) 1
    let g := Nat.land (Nat.shiftRight c_win (Nat.sub lim0 lv)) mw
    let ok :=
      if Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w)) g) mw) 1 then
        testCandR2 ctzFuel B a A c lv
      else true
    ok && checkSmallL_R2 ctzFuel B t a A c lim0 c_win h l

def checkMidL_R2 (ctzFuel B t a A c c_lo h : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let jv := Nat.add j 1
    let w := if Nat.ble 64 (Nat.add t (Nat.add A jv)) then 64 else Nat.add t (Nat.add A jv)
    let mw := Nat.sub (Nat.shiftLeft 1 w) 1
    let g := Nat.land (Nat.shiftLeft c_lo jv) mw
    if Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w)) g) mw) 1 then
      testCandR2 ctzFuel B a A c 0
    else
      checkMidL_R2 ctzFuel B t a A c c_lo h j

def checkHitBit_R2 (ctzFuel B a A c h j bit : ℕ) : Bool :=
  let m := Nat.shiftRight bit 5
  let m32 := Nat.shiftLeft m 5
  if Nat.ble j m32 then
    let q := Nat.sub m32 j
    if Nat.ble (Nat.add q 64) A then
      let m64 := 18446744073709551615
      let g := Nat.land (Nat.shiftRight c q) m64
      if Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 64)) g) m64) 1 then
        testCandR2 ctzFuel B a A c (Nat.sub A q)
      else true
    else true
  else true

def checkSwarJ_R2 (ctzFuel B a A c h hm1 k cm rep m31 car : ℕ) : ℕ → Bool
  | 0 => true
  | jj + 1 =>
    bindB (Nat.land (Nat.shiftRight h jj) 2147483647) fun p0 =>
    bindB (Nat.xor car (Nat.land (Nat.add (Nat.xor cm (Nat.mul p0 rep)) m31) car)) fun z0 =>
    scanSwarHits ctzFuel (Nat.add k 1) z0 (checkHitBit_R2 ctzFuel B a A c h jj) &&
    bindB (Nat.land (Nat.shiftRight hm1 jj) 2147483647) fun p1 =>
    (if Nat.beq p1 p0 then true
     else
       bindB (Nat.xor car (Nat.land (Nat.add (Nat.xor cm (Nat.mul p1 rep)) m31) car)) fun z1 =>
       scanSwarHits ctzFuel (Nat.add k 1) z1 (checkHitBit_R2 ctzFuel B a A c h jj)) &&
    checkSwarJ_R2 ctzFuel B a A c h hm1 k cm rep m31 car jj

def checkR2Loop (ctzFuel N B t t1Pow mask128 maskP : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | cnt' + 1, a, c, k, rep, m31, car =>
    bindB (Nat.sub N a) fun A =>
    bindB (if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add k 1 else k) fun k' =>
    bindB (if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft rep 32) 1 else rep) fun rep' =>
    bindB (if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft m31 32) 2147483647 else m31) fun m31' =>
    bindB (if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft car 32) 2147483648 else car) fun car' =>
    (if Nat.ble a (Nat.add t 1) && Nat.blt a N && Nat.blt (Nat.pow 3 a) t1Pow then
       true
     else
       let m64 := 18446744073709551615
       bindB (Nat.land (Nat.shiftRight c A) m64) fun h =>
       (if Nat.beq A 0 || Nat.ble h 1 then testCandR2 ctzFuel B a A c 0 else true) &&
       (if Nat.beq A 0 then true
        else
          bindB (if Nat.ble 63 A then 63 else A) fun lim1 =>
          bindB (Nat.land (Nat.shiftRight c (Nat.sub A lim1)) mask128) fun c_win =>
          bindB (Nat.land c m64) fun c_lo =>
          checkSmallL_R2 ctzFuel B t a A c lim1 c_win h lim1 &&
          checkMidL_R2 ctzFuel B t a A c c_lo h 63) &&
       (if Nat.ble 64 A then
          Nat.ble A (Nat.add (Nat.mul 32 k') 32) &&
          bindB (Nat.land c m31') fun cm =>
          bindB (Nat.land (Nat.add h m64) m64) fun hm1 =>
          checkSwarJ_R2 ctzFuel B a A c h hm1 k' cm rep' m31' car' 32
        else true)) &&
    bindB (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindB (Nat.sub a 1) fun a_next =>
    checkR2Loop ctzFuel N B t t1Pow mask128 maskP cnt' a_next c_next k' rep' m31' car'

/-- Range-chunkable 2-rise checker verifying all odd `n < 2^N` with first rise `a ∈ (a_lo, a_hi]`. -/
def checkR2Range (N B a_lo a_hi : ℕ) : Bool :=
  Nat.ble 1 N && Nat.ble N B && Nat.ble a_lo a_hi && Nat.ble a_hi N &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.shiftLeft 1 (Nat.add t 1)) fun t1Pow =>
  bindB (Nat.sub (Nat.shiftLeft 1 128) 1) fun mask128 =>
  bindB (Nat.add N 64) fun P =>
  bindB (Nat.add (Nat.shiftRight (Nat.add B N) 8) 32) fun ctzFuel =>
  bindB (Nat.sub a_hi a_lo) fun cnt =>
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (invPow3Oracle a_hi P) fun c_init =>
  bindB (Nat.add (Nat.shiftRight (Nat.sub N a_hi) 5) 2) fun k_init =>
  bindB (rep32 k_init) fun rep_init =>
  bindB (mask31 k_init) fun m31_init =>
  bindB (carry31 k_init) fun car_init =>
    Nat.beq (Nat.land (Nat.mul (Nat.pow 3 a_hi) c_init) maskP) 1 &&
    checkR2Loop ctzFuel N B t t1Pow mask128 maskP cnt a_hi c_init k_init rep_init m31_init car_init

def checkR2 (N B : ℕ) : Bool :=
  checkR2Range N B 0 N

private lemma m64_eq : (18446744073709551615 : ℕ) = 2 ^ 64 - 1 := by decide

private lemma land_m64_eq_mod (x : ℕ) : Nat.land x 18446744073709551615 = x % 2 ^ 64 := by
  have : (18446744073709551615 : ℕ) = Nat.sub (Nat.shiftLeft 1 64) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma land_m31_eq_mod (x : ℕ) : Nat.land x 2147483647 = x % 2 ^ 31 := by
  have : (2147483647 : ℕ) = Nat.sub (Nat.shiftLeft 1 31) 1 := by decide
  rw [this, land_mask_eq_mod]

private lemma checkSmallL_R2_mem {ctzFuel B t a A c lim0 c_win h : ℕ}
    (hlim0_63 : lim0 ≤ 63) (hlim0_A : lim0 ≤ A)
    (hc_win : c_win = (c / 2 ^ (A - lim0)) % 2 ^ 128) :
    ∀ (lim l : ℕ), 1 ≤ l → l ≤ lim → lim ≤ lim0 →
    checkSmallL_R2 ctzFuel B t a A c lim0 c_win h lim = true →
    let w := min 64 (t + l)
    ((h % 2 ^ w + 2 ^ w - ((c / 2 ^ (A - l)) % 2 ^ w)) % 2 ^ w) ≤ 1 →
    testCandR2 ctzFuel B a A c l = true
  | 0, l, hl1, hle, _, _, _ => by omega
  | lim + 1, l, hl1, hle, hlim_le, hchk, hbor => by
    unfold checkSmallL_R2 at hchk
    obtain ⟨hok, hrec⟩ := Bool.and_eq_true_iff.mp hchk
    rcases (by omega : l ≤ lim ∨ l = lim + 1) with hle' | rfl
    · exact checkSmallL_R2_mem hlim0_63 hlim0_A hc_win lim l hl1 hle' (by omega) hrec hbor
    · set w := if Nat.ble 64 (Nat.add t (Nat.add lim 1)) then 64 else Nat.add t (Nat.add lim 1)
      have hw_eq : w = min 64 (t + (lim + 1)) := by
        change (if Nat.ble 64 (t + (lim + 1)) then 64 else t + (lim + 1)) = min 64 (t + (lim + 1))
        cases hble : Nat.ble 64 (t + (lim + 1))
        · rw [ite_cond_false]
          have : ¬ 64 ≤ t + (lim + 1) := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
          omega
        · rw [ite_cond_true]
          have := Nat.le_of_ble_eq_true hble; omega
      have hw_le64 : w ≤ 64 := by rw [hw_eq]; exact Nat.min_le_left 64 _
      have hc_win_mod : (c_win / 2 ^ (lim0 - (lim + 1))) % 2 ^ w =
          (c / 2 ^ (A - (lim + 1))) % 2 ^ w := by
        obtain ⟨d, hd_def⟩ : ∃ d, d = lim0 - (lim + 1) := ⟨_, rfl⟩
        have hdw_le : d + w ≤ 128 := by omega
        have hdvd128 : 2 ^ d * 2 ^ w ∣ 2 ^ 128 := by
          rw [← pow_add]; exact Nat.pow_dvd_pow 2 hdw_le
        rw [hc_win, ← hd_def, div_mod_eq_mod_mul_div _ _ _ (by positivity) (by positivity),
          Nat.mod_mod_of_dvd _ hdvd128,
          ← div_mod_eq_mod_mul_div _ _ _ (by positivity) (by positivity),
          Nat.div_div_eq_div_mul, ← pow_add]
        have hexp : A - lim0 + d = A - (lim + 1) := by omega
        rw [hexp]
      have hcond : Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w))
          (Nat.land (Nat.shiftRight c_win (Nat.sub lim0 (Nat.add lim 1)))
            (Nat.sub (Nat.shiftLeft 1 w) 1))) (Nat.sub (Nat.shiftLeft 1 w) 1)) 1 = true := by
        rw [land_mask_eq_mod, land_mask_eq_mod]
        simp only [nat_shr_eq, nat_sub_eq, nat_add_eq, nat_shl_eq, Nat.shiftRight_eq_div_pow,
          Nat.shiftLeft_eq, one_mul]
        rw [hc_win_mod]
        rw [← hw_eq] at hbor
        set g := (c / 2 ^ (A - (lim + 1))) % 2 ^ w
        have hg_lt : g < 2 ^ w := Nat.mod_lt _ (by positivity)
        have hmod_eq : (h + 2 ^ w - g) % 2 ^ w = (h % 2 ^ w + 2 ^ w - g) % 2 ^ w := by
          conv_lhs => rw [← Nat.div_add_mod h (2 ^ w)]
          have : 2 ^ w * (h / 2 ^ w) + h % 2 ^ w + 2 ^ w - g =
              (h % 2 ^ w + 2 ^ w - g) + 2 ^ w * (h / 2 ^ w) := by omega
          rw [this, Nat.add_mul_mod_self_left]
        rw [hmod_eq]
        exact Nat.ble_eq_true_of_le hbor
      rw [hcond, ite_cond_true] at hok
      exact hok

private lemma checkMidL_R2_mem {ctzFuel B t a A c c_lo h : ℕ} :
    ∀ (lim j : ℕ), 1 ≤ j → j ≤ lim →
    checkMidL_R2 ctzFuel B t a A c c_lo h lim = true →
    let w := min 64 (t + (A + j))
    ((h % 2 ^ w + 2 ^ w - ((c_lo * 2 ^ j) % 2 ^ w)) % 2 ^ w) ≤ 1 →
    testCandR2 ctzFuel B a A c 0 = true
  | 0, _, hj1, hle, _, _ => by omega
  | lim + 1, j, hj1, hle, hchk, hbor => by
    unfold checkMidL_R2 at hchk
    dsimp only at hchk
    set w := if Nat.ble 64 (Nat.add t (Nat.add A (Nat.add lim 1))) then 64
             else Nat.add t (Nat.add A (Nat.add lim 1))
    by_cases hhit : Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w))
        (Nat.land (Nat.shiftLeft c_lo (Nat.add lim 1)) (Nat.sub (Nat.shiftLeft 1 w) 1)))
        (Nat.sub (Nat.shiftLeft 1 w) 1)) 1 = true
    · rw [hhit, ite_cond_true] at hchk
      exact hchk
    · have hfalse : Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 w))
          (Nat.land (Nat.shiftLeft c_lo (Nat.add lim 1)) (Nat.sub (Nat.shiftLeft 1 w) 1)))
          (Nat.sub (Nat.shiftLeft 1 w) 1)) 1 = false := Bool.eq_false_iff.mpr hhit
      rw [hfalse, ite_cond_false] at hchk
      rcases (by omega : j ≤ lim ∨ j = lim + 1) with hle' | rfl
      · exact checkMidL_R2_mem lim j hj1 hle' hchk hbor
      · exfalso
        apply hhit
        have hw_eq : w = min 64 (t + (A + (lim + 1))) := by
          change (if Nat.ble 64 (t + (A + (lim + 1))) then 64 else t + (A + (lim + 1))) =
            min 64 (t + (A + (lim + 1)))
          cases hble : Nat.ble 64 (t + (A + (lim + 1)))
          · rw [ite_cond_false]
            have : ¬ 64 ≤ t + (A + (lim + 1)) := fun hh => by
              rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
            omega
          · rw [ite_cond_true]
            have := Nat.le_of_ble_eq_true hble; omega
        rw [land_mask_eq_mod, land_mask_eq_mod]
        simp only [nat_sub_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
        rw [← hw_eq] at hbor
        set g := (c_lo * 2 ^ (lim + 1)) % 2 ^ w
        have hg_lt : g < 2 ^ w := Nat.mod_lt _ (by positivity)
        have hmod_eq : (h + 2 ^ w - g) % 2 ^ w = (h % 2 ^ w + 2 ^ w - g) % 2 ^ w := by
          conv_lhs => rw [← Nat.div_add_mod h (2 ^ w)]
          have : 2 ^ w * (h / 2 ^ w) + h % 2 ^ w + 2 ^ w - g =
              (h % 2 ^ w + 2 ^ w - g) + 2 ^ w * (h / 2 ^ w) := by omega
          rw [this, Nat.add_mul_mod_self_left]
        rw [hmod_eq]
        exact Nat.ble_eq_true_of_le hbor

private lemma checkSwarJ_R2_mem {ctzFuel B a A c h hm1 k : ℕ}
    (hh_lt : h < 2 ^ 64) (hhm1 : hm1 = (h + (2 ^ 64 - 1)) % 2 ^ 64) :
    ∀ (lim j m : ℕ), j < lim → j < 32 → m < k → j ≤ 32 * m → 32 * m - j + 64 ≤ A →
    checkSwarJ_R2 ctzFuel B a A c h hm1 k (Nat.land c (mask31 k))
      (rep32 k) (mask31 k) (carry31 k) lim = true →
    ((h + 2 ^ 64 - ((c / 2 ^ (32 * m - j)) % 2 ^ 64)) % 2 ^ 64) ≤ 1 →
    testCandR2 ctzFuel B a A c (A - (32 * m - j)) = true
  | 0, _, _, hj, _, _, _, _, _, _ => by omega
  | lim + 1, j, m, hj, hj32, hm_lt, hjm, hqA, hchk, hbor => by
    unfold checkSwarJ_R2 at hchk
    simp only [bindB_eq, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hscan0, hscan1, hrec⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact checkSwarJ_R2_mem hh_lt hhm1 lim j m hlt hj32 hm_lt hjm hqA hrec hbor
    · set q := 32 * m - j
      set g := (c / 2 ^ q) % 2 ^ 64
      have hg_lt : g < 2 ^ 64 := Nat.mod_lt _ (by positivity)
      have hsub31 : (c / 2 ^ (32 * m)) % 2 ^ 31 = (g / 2 ^ j) % 2 ^ 31 := by
        have hqm : 32 * m = q + j := by omega
        rw [hqm, pow_add, ← Nat.div_div_eq_div_mul,
          div_mod_eq_mod_mul_div (c / 2 ^ q) (2 ^ j) (2 ^ 31) (by positivity) (by positivity),
          div_mod_eq_mod_mul_div g (2 ^ j) (2 ^ 31) (by positivity) (by positivity),
          ← pow_add, Nat.mod_mod_of_dvd (c / 2 ^ q) (Nat.pow_dvd_pow 2 (by omega))]
      have hcases : g = h ∨ g = hm1 := by
        by_cases hgh : g ≤ h
        · have hlt64 : h - g < 2 ^ 64 := by omega
          have hmod : (h + 2 ^ 64 - g) % 2 ^ 64 = h - g := by
            have : h + 2 ^ 64 - g = (h - g) + 2 ^ 64 * 1 := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt64]
          rw [hmod] at hbor
          rcases (by omega : h - g = 0 ∨ h - g = 1) with h0 | h1
          · exact Or.inl (by omega)
          · refine Or.inr ?_
            rw [hhm1]
            have : h + (2 ^ 64 - 1) = (h - 1) + 2 ^ 64 * 1 := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            omega
        · have hlt64 : h + 2 ^ 64 - g < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hlt64] at hbor
          refine Or.inr ?_
          have hh0 : h = 0 ∧ g = 2 ^ 64 - 1 := by omega
          rw [hhm1, hh0.1, hh0.2, zero_add, Nat.mod_eq_of_lt (by decide)]
      set p0 := Nat.land (Nat.shiftRight h j) 2147483647
      set p1 := Nat.land (Nat.shiftRight hm1 j) 2147483647
      have hp0_eq : p0 = (h / 2 ^ j) % 2 ^ 31 := by
        simp only [p0, land_m31_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have hp1_eq : p1 = (hm1 / 2 ^ j) % 2 ^ 31 := by
        simp only [p1, land_m31_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have hhit : checkHitBit_R2 ctzFuel B a A c h j (32 * m + 31) = true := by
        rcases hcases with rfl | hgm1
        · have htb := swar_detect_bit hm_lt (p := p0) (by rw [hp0_eq]; exact Nat.mod_lt _ (by positivity))
            (by rw [hsub31, hp0_eq])
          exact scanSwarHits_sound ctzFuel (Nat.add k 1) _ _ (32 * m + 31) hscan0 htb
        · by_cases hp_eq : Nat.beq p1 p0 = true
          · have hp10 : p1 = p0 := Nat.eq_of_beq_eq_true hp_eq
            have htb := swar_detect_bit hm_lt (p := p0) (by rw [hp0_eq]; exact Nat.mod_lt _ (by positivity))
              (by rw [hsub31, hgm1, ← hp1_eq, hp10])
            exact scanSwarHits_sound ctzFuel (Nat.add k 1) _ _ (32 * m + 31) hscan0 htb
          · have hp_f : Nat.beq p1 p0 = false := Bool.eq_false_iff.mpr hp_eq
            rw [hp_f, ite_cond_false] at hscan1
            have htb := swar_detect_bit hm_lt (p := p1) (by rw [hp1_eq]; exact Nat.mod_lt _ (by positivity))
              (by rw [hsub31, hgm1, hp1_eq])
            exact scanSwarHits_sound ctzFuel (Nat.add k 1) _ _ (32 * m + 31) hscan1 htb
      unfold checkHitBit_R2 at hhit
      dsimp only at hhit
      have hm_div : Nat.shiftRight (32 * m + 31) 5 = m := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow]; omega
      have hm_shl : Nat.shiftLeft m 5 = 32 * m := by
        rw [nat_shl_eq, Nat.shiftLeft_eq]; omega
      rw [hm_div, hm_shl] at hhit
      have hb1 : Nat.ble j (32 * m) = true := Nat.ble_eq_true_of_le hjm
      rw [hb1, ite_cond_true] at hhit
      have hb2 : Nat.ble (Nat.add (Nat.sub (32 * m) j) 64) A = true :=
        Nat.ble_eq_true_of_le hqA
      rw [hb2, ite_cond_true] at hhit
      have hb3 : Nat.ble (Nat.land (Nat.sub (Nat.add h (Nat.shiftLeft 1 64))
          (Nat.land (Nat.shiftRight c (Nat.sub (32 * m) j)) 18446744073709551615))
          18446744073709551615) 1 = true := by
        rw [land_m64_eq_mod, land_m64_eq_mod]
        simp only [nat_sub_eq, nat_add_eq, nat_shl_eq, nat_shr_eq, Nat.shiftLeft_eq,
          Nat.shiftRight_eq_div_pow, one_mul]
        exact Nat.ble_eq_true_of_le hbor
      rw [hb3, ite_cond_true] at hhit
      simpa [nat_sub_eq] using hhit

private lemma testCandR2_sound {ctzFuel B a A c l m₁ n : ℕ}
    (hm_odd : m₁ % 2 = 1) (hn_eq : n + 1 = 2 ^ a * m₁)
    (hu_eq : if A = 0 then m₁ = 1
             else if l = 0 then m₁ = c % 2 ^ A
             else m₁ = (c % 2 ^ A + 2 ^ A - (2 ^ l * c) % 2 ^ A) % 2 ^ A)
    (htest : testCandR2 ctzFuel B a A c l = true) :
    riseSum 2 n ≤ B := by
  unfold testCandR2 at htest
  by_cases hA0 : A = 0
  · subst hA0
    simp only [↓reduceIte] at hu_eq
    subst hu_eq
    simp only [Nat.beq_refl, ↓reduceIte] at htest
    have hn : n = Nat.sub (Nat.shiftLeft 1 a) 1 := by
      simp only [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
      omega
    rw [← hn] at htest
    exact fastReplay_sound ctzFuel 2 B n htest
  · have hA_beq : Nat.beq A 0 = false := Bool.eq_false_iff.mpr fun h => hA0 (Nat.eq_of_beq_eq_true h)
    rw [hA_beq, ite_cond_false] at htest
    simp only [bindB_eq, if_neg hA0] at htest hu_eq
    by_cases hl0 : l = 0
    · subst hl0
      simp only [↓reduceIte] at hu_eq
      simp only [Nat.beq_refl, ↓reduceIte, land_mask_eq_mod] at htest
      have hn : n = Nat.sub (Nat.shiftLeft (c % 2 ^ A) a) 1 := by
        simp only [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, ← hu_eq, mul_comm m₁]
        omega
      rw [← hn] at htest
      exact fastReplay_sound ctzFuel 2 B n htest
    · have hl_beq : Nat.beq l 0 = false := Bool.eq_false_iff.mpr fun h => hl0 (Nat.eq_of_beq_eq_true h)
      rw [hl_beq, ite_cond_false] at htest
      simp only [if_neg hl0] at hu_eq
      rw [land_mask_eq_mod, land_mask_eq_mod, land_mask_eq_mod] at htest
      have hshl_c : Nat.shiftLeft c l = 2 ^ l * c := by
        rw [nat_shl_eq, Nat.shiftLeft_eq, mul_comm]
      have hshl_1 : Nat.shiftLeft 1 A = 2 ^ A := by
        rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul]
      simp only [hshl_c, hshl_1, nat_add_eq, nat_sub_eq, ← hu_eq] at htest
      have hn : n = m₁ <<< a - 1 := by
        simp only [Nat.shiftLeft_eq, mul_comm m₁]
        omega
      rw [nat_shl_eq, ← hn] at htest
      exact fastReplay_sound ctzFuel 2 B n htest

private lemma bindB_true_iff {x : ℕ} {f : ℕ → Bool} :
    bindB x f = true ↔ ∃ y, y = x ∧ f y = true :=
  ⟨fun h => ⟨x, rfl, by rwa [bindB_eq] at h⟩, fun ⟨_, hy, hf⟩ => by rw [bindB_eq, ← hy]; exact hf⟩

private lemma k_step_invs {k rep m31 car A k' rep' m31' car' : ℕ}
    (hrep : rep = rep32 k) (hm31 : m31 = mask31 k) (hcar : car = carry31 k)
    (hk' : k' = if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add k 1 else k)
    (hrep' : rep' = if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft rep 32) 1 else rep)
    (hm31' : m31' = if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft m31 32) 2147483647 else m31)
    (hcar' : car' = if Nat.ble (Nat.add (Nat.mul 32 k) 33) A then Nat.add (Nat.shiftLeft car 32) 2147483648 else car) :
    rep' = rep32 k' ∧ m31' = mask31 k' ∧ car' = carry31 k' := by
  rw [hk', hrep', hm31', hcar']
  cases Nat.ble (Nat.add (Nat.mul 32 k) 33) A
  · simp only [ite_cond_false]
    exact ⟨hrep, hm31, hcar⟩
  · rw [ite_cond_true, ite_cond_true, ite_cond_true, ite_cond_true, hrep, hm31, hcar,
      nat_add_eq (a := k)]
    refine ⟨rfl, ?_, ?_⟩
    · unfold mask31; dsimp only [rep32]
      simp only [nat_mul_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq]; ring
    · unfold carry31; dsimp only [rep32]
      simp only [nat_mul_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq]; ring

private lemma checkR2_extract_cong {N B t P a A c n : ℕ}
    (hNB : N ≤ B) (ht : t = B + 1 - N) (hP : P = N + 64)
    (ha1 : 1 ≤ a) (ha_ltN : a < N) (hA : A = N - a)
    (hinv : (3 ^ a * c) % 2 ^ P = 1)
    (hn_lt : n < 2 ^ N) (ha_eq : (riseStep n).1 = a) (hgeB1 : B + 1 ≤ riseSum 2 n) :
    ∃ m₁ l, 1 ≤ l ∧ m₁ % 2 = 1 ∧ m₁ < 2 ^ A ∧ n + 1 = 2 ^ a * m₁ ∧
      (m₁ + 2 ^ l * c) % 2 ^ (A + min 64 (t + l)) = c % 2 ^ (A + min 64 (t + l)) := by
  dsimp only [riseSum] at hgeB1
  rw [ha_eq] at hgeB1
  have hctz_a : ctz (n + 1) = a := ha_eq
  obtain ⟨m₁, hm1_def⟩ : ∃ m₁, m₁ = (n + 1) / 2 ^ a := ⟨_, rfl⟩
  have hm_odd : m₁ % 2 = 1 := by
    rw [hm1_def, ← hctz_a]; exact div_two_pow_ctz_odd (by omega)
  have hm_pos : 1 ≤ m₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm_odd
  have hn_eq : n + 1 = 2 ^ a * m₁ := by
    rw [hm1_def, ← hctz_a]; exact (Nat.mul_div_cancel' (two_pow_ctz_dvd (n + 1))).symm
  have hm_lt : m₁ < 2 ^ A := by
    have hN_split : 2 ^ N = 2 ^ a * 2 ^ A := by rw [← pow_add]; congr 1; omega
    by_contra hm_ge
    replace hm_ge : 2 ^ A ≤ m₁ := Nat.le_of_not_lt hm_ge
    have hge_N : 2 ^ N ≤ n + 1 := by rw [hn_eq, hN_split]; exact Nat.mul_le_mul_left _ hm_ge
    have heq_N : n + 1 = 2 ^ N := by omega
    have hctz_N : ctz (2 ^ N) = N := (ctz_unique (q := 1) (by decide) (by simp)).1
    rw [heq_N, hctz_N] at hctz_a
    omega
  have h3_odd := three_pow_odd a
  have h3m_odd : (3 ^ a * m₁) % 2 = 1 := by rw [Nat.mul_mod, h3_odd, hm_odd]
  have h3m_ge : 3 ≤ 3 ^ a * m₁ := by
    have : 3 ^ 1 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha1
    nlinarith
  obtain ⟨peak, hpeak_def⟩ : ∃ peak, peak = 3 ^ a * m₁ - 1 := ⟨_, rfl⟩
  have hpeak_pos : 0 < peak := by omega
  have hpeak_even : peak % 2 = 0 := by omega
  obtain ⟨l, hl_def⟩ : ∃ l, l = ctz peak := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl_def]
    exact le_ctz_of_two_pow_dvd hpeak_pos ⟨peak / 2, by omega⟩
  have hn1_eq : 2 ^ l * (riseStep n).2 = peak := by
    have : (riseStep n).2 = peak / 2 ^ l := by
      dsimp only [riseStep]
      rw [hctz_a, ← hm1_def, ← hpeak_def, ← hl_def]
    rw [this, hl_def]
    exact Nat.mul_div_cancel' (two_pow_ctz_dvd peak)
  have hb_ge : A + t ≤ (riseStep (riseStep n).2).1 := by omega
  have hdvd_b : 2 ^ (A + t) ∣ ((riseStep n).2 + 1) :=
    dvd_trans (Nat.pow_dvd_pow 2 hb_ge) (two_pow_ctz_dvd ((riseStep n).2 + 1))
  have hdvd_full : 2 ^ (A + t + l) ∣ (3 ^ a * m₁ + 2 ^ l - 1) := by
    obtain ⟨q₂, hq₂⟩ := hdvd_b
    refine ⟨q₂, ?_⟩
    have h1 : 3 ^ a * m₁ + 2 ^ l - 1 = peak + 2 ^ l := by
      rw [hpeak_def]
      exact Nat.sub_add_comm (le_trans (by decide : 1 ≤ 3) h3m_ge)
    have h2 : peak + 2 ^ l = 2 ^ l * ((riseStep n).2 + 1) := by rw [← hn1_eq]; ring
    rw [h1, h2, hq₂, pow_add]
    ring
  obtain ⟨W, hW_def⟩ : ∃ W, W = min 64 (t + l) := ⟨_, rfl⟩
  have hAW_le_atl : A + W ≤ A + t + l := by
    have : W ≤ t + l := by rw [hW_def]; exact Nat.min_le_right 64 _
    omega
  have hAW_le_P : A + W ≤ P := by
    have : W ≤ 64 := by rw [hW_def]; exact Nat.min_le_left 64 _
    omega
  have hcong_raw : (3 ^ a * m₁ + 2 ^ l) % 2 ^ (A + W) = 1 % 2 ^ (A + W) := by
    obtain ⟨q₃, hq₃⟩ := dvd_trans (Nat.pow_dvd_pow 2 hAW_le_atl) hdvd_full
    have hsum : 3 ^ a * m₁ + 2 ^ l = 1 + 2 ^ (A + W) * q₃ := by
      have hge1 : 1 ≤ 3 ^ a * m₁ + 2 ^ l :=
        le_trans (by decide) (Nat.le_add_right_of_le h3m_ge)
      exact (Nat.sub_eq_iff_eq_add hge1).mp hq₃ |>.trans (Nat.add_comm _ 1)
    rw [hsum, Nat.add_mul_mod_self_left]
  have hcong := mul_inv_mod_cancel (Nat.pow_dvd_pow 2 hAW_le_P) hinv hcong_raw
  rw [hW_def] at hcong
  exact ⟨m₁, l, hl1, hm_odd, hm_lt, hn_eq, hcong⟩

private lemma checkR2_dispatch {ctzFuel B t a A c lim1 c_win c_lo h k' rep' m31' car' m₁ l n : ℕ}
    (hA0 : A ≠ 0) (hlim1 : lim1 = min 63 A)
    (hc_win : c_win = (c / 2 ^ (A - lim1)) % 2 ^ 128)
    (hc_lo : c_lo = Nat.land c 18446744073709551615)
    (hh_eq : h = (c / 2 ^ A) % 2 ^ 64)
    (hrep' : rep' = rep32 k') (hm31' : m31' = mask31 k') (hcar' : car' = carry31 k')
    (hl1 : 1 ≤ l) (hm_odd : m₁ % 2 = 1) (hm_lt : m₁ < 2 ^ A) (hn_eq : n + 1 = 2 ^ a * m₁)
    (hcong : (m₁ + 2 ^ l * c) % 2 ^ (A + min 64 (t + l)) = c % 2 ^ (A + min 64 (t + l)))
    (hbranch0 : (if Nat.beq A 0 || Nat.ble h 1 then testCandR2 ctzFuel B a A c 0 else true) = true)
    (hsmall : checkSmallL_R2 ctzFuel B t a A c lim1 c_win h lim1 = true)
    (hmid : checkMidL_R2 ctzFuel B t a A c c_lo h 63 = true)
    (hswar : (if Nat.ble 64 A then
                Nat.ble A (Nat.add (Nat.mul 32 k') 32) &&
                bindB (Nat.land c m31') fun cm =>
                bindB (Nat.land (Nat.add h 18446744073709551615) 18446744073709551615) fun hm1 =>
                checkSwarJ_R2 ctzFuel B a A c h hm1 k' cm rep' m31' car' 32
              else true) = true) :
    riseSum 2 n ≤ B := by
  have hh_lt : h < 2 ^ 64 := by rw [hh_eq]; exact Nat.mod_lt _ (by positivity)
  obtain ⟨W, hW_def⟩ : ∃ W, W = min 64 (t + l) := ⟨_, rfl⟩
  rw [← hW_def] at hcong
  have hW_le64 : W ≤ 64 := by rw [hW_def]; exact Nat.min_le_left 64 _
  obtain ⟨hm1_val, hborW⟩ := window_borrow_r2 hm_lt hcong
  by_cases hl_small : l ≤ min 63 A
  · have hdiv_eq : (2 ^ l * c) / 2 ^ A = c / 2 ^ (A - l) := by
      have hA_split : 2 ^ A = 2 ^ l * 2 ^ (A - l) := by rw [← pow_add]; congr 1; omega
      rw [hA_split, Nat.mul_div_mul_left _ _ (by positivity)]
    have hh_modW : h % 2 ^ W = (c / 2 ^ A) % 2 ^ W := by
      rw [hh_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hW_le64)]
    have hbor' : ((h % 2 ^ W + 2 ^ W - ((c / 2 ^ (A - l)) % 2 ^ W)) % 2 ^ W) ≤ 1 := by
      rw [hh_modW, ← hdiv_eq]; exact hborW
    rw [hW_def] at hbor'
    have hlim1_63 : lim1 ≤ 63 := by rw [hlim1]; exact Nat.min_le_left 63 A
    have hlim1_A : lim1 ≤ A := by rw [hlim1]; exact Nat.min_le_right 63 A
    have htest := checkSmallL_R2_mem hlim1_63 hlim1_A hc_win lim1 l hl1
      (by rwa [hlim1]) (le_refl _) hsmall hbor'
    exact testCandR2_sound hm_odd hn_eq (by simp [hA0, show l ≠ 0 by omega, hm1_val]) htest
  · by_cases hl_leA : l ≤ A
    · have hl_ge64 : 64 ≤ l := by omega
      have hA_ge64 : 64 ≤ A := by omega
      have hW64 : W = 64 := by omega
      rw [Nat.ble_eq_true_of_le hA_ge64, ite_cond_true] at hswar
      obtain ⟨hk_bound, hswar_call⟩ := Bool.and_eq_true_iff.mp hswar
      have hA_le_k' : A ≤ 32 * k' + 32 := Nat.le_of_ble_eq_true hk_bound
      obtain ⟨q, hq_def⟩ : ∃ q, q = A - l := ⟨_, rfl⟩
      obtain ⟨m, hm_def⟩ : ∃ m, m = (q + 31) / 32 := ⟨_, rfl⟩
      obtain ⟨j, hj_def⟩ : ∃ j, j = 32 * m - q := ⟨_, rfl⟩
      have hj32 : j < 32 := by omega
      have hjm : j ≤ 32 * m := by omega
      have hqm : 32 * m - j = q := by omega
      have hqA : 32 * m - j + 64 ≤ A := by omega
      have hm_lt_k' : m < k' := by omega
      have hdiv_eq : (2 ^ l * c) / 2 ^ A = c / 2 ^ q := by
        have hA_split : 2 ^ A = 2 ^ l * 2 ^ q := by rw [← pow_add]; congr 1; omega
        rw [hA_split, Nat.mul_div_mul_left _ _ (by positivity)]
      have hbor64 : ((h + 2 ^ 64 - ((c / 2 ^ (32 * m - j)) % 2 ^ 64)) % 2 ^ 64) ≤ 1 := by
        rw [hqm, hh_eq, ← hdiv_eq]
        rw [hW64] at hborW
        exact hborW
      obtain ⟨cm, hcm_def, hswar_call⟩ := bindB_true_iff.mp hswar_call
      obtain ⟨hm1, hhm1_def, hswar_call⟩ := bindB_true_iff.mp hswar_call
      have hhm1_eq : hm1 = (h + (2 ^ 64 - 1)) % 2 ^ 64 := by
        rw [hhm1_def, land_m64_eq_mod, nat_add_eq, m64_eq]
      rw [hcm_def, hrep', hm31', hcar'] at hswar_call
      have htest := checkSwarJ_R2_mem hh_lt hhm1_eq 32 j m hj32 hj32 hm_lt_k' hjm hqA
        hswar_call hbor64
      have hAq : A - (32 * m - j) = l := by omega
      rw [hAq] at htest
      exact testCandR2_sound hm_odd hn_eq (by simp [hA0, show l ≠ 0 by omega, hm1_val]) htest
    · have hl_gtA : A < l := by omega
      have hm1_zero : m₁ = c % 2 ^ A := by
        have hdvdA : 2 ^ A ∣ 2 ^ l * c :=
          dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.le_of_lt hl_gtA)) c
        rw [hm1_val, Nat.mod_eq_zero_of_dvd hdvdA, Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
      by_cases hl_mid : l ≤ A + 63
      · obtain ⟨j, hj_def⟩ : ∃ j, j = l - A := ⟨_, rfl⟩
        have hj1 : 1 ≤ j := by omega
        have hj63 : j ≤ 63 := by omega
        have hl_eq : l = A + j := by omega
        have hdiv_eq : (2 ^ l * c) / 2 ^ A = c * 2 ^ j := by
          have : 2 ^ l * c = 2 ^ A * (c * 2 ^ j) := by rw [hl_eq, pow_add]; ring
          rw [this, Nat.mul_div_cancel_left _ (by positivity)]
        have hclo_mod : (c_lo * 2 ^ j) % 2 ^ W = (c * 2 ^ j) % 2 ^ W := by
          rw [hc_lo, land_m64_eq_mod, Nat.mul_mod, Nat.mod_mod_of_dvd c (Nat.pow_dvd_pow 2 hW_le64),
            ← Nat.mul_mod]
        have hh_modW : h % 2 ^ W = (c / 2 ^ A) % 2 ^ W := by
          rw [hh_eq, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hW_le64)]
        have hbor_mid :
            ((h % 2 ^ W + 2 ^ W - ((c_lo * 2 ^ j) % 2 ^ W)) % 2 ^ W) ≤ 1 := by
          rw [hh_modW, hclo_mod, ← hdiv_eq]; exact hborW
        have hW_eq : W = min 64 (t + (A + j)) := by rw [hW_def, ← hl_eq]
        rw [hW_eq] at hbor_mid
        have htest := checkMidL_R2_mem 63 j hj1 hj63 hmid hbor_mid
        exact testCandR2_sound (l := 0) hm_odd hn_eq (by simp [hA0, hm1_zero]) htest
      · have hl_ge64 : 64 ≤ l := by omega
        have hW64 : W = 64 := by omega
        have hdiv_mod0 : ((2 ^ l * c) / 2 ^ A) % 2 ^ 64 = 0 := by
          have hsplit : 2 ^ l * c = 2 ^ A * (2 ^ 64 * (2 ^ (l - A - 64) * c)) := by
            have hexp : l = A + 64 + (l - A - 64) := by omega
            conv_lhs => rw [hexp, pow_add, pow_add]
            ring
          rw [hsplit, Nat.mul_div_cancel_left _ (by positivity)]
          exact Nat.mul_mod_right (2 ^ 64) _
        have hbor_step : ∀ M : ℕ, h < M → (h + M - 0) % M ≤ 1 → h ≤ 1 := by
          intro M hhM hb
          have hsub : h + M - 0 = h + M := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hhM] at hb
          exact hb
        rw [hW64] at hborW
        have heq_inner :
            ((c / 2 ^ A) % 2 ^ 64 + 2 ^ 64 - ((2 ^ l * c) / 2 ^ A) % 2 ^ 64) % 2 ^ 64 =
            (h + 2 ^ 64 - 0) % 2 ^ 64 :=
          congrArg (· % 2 ^ 64)
            (congrArg₂ (fun x y => x + 2 ^ 64 - y) hh_eq.symm hdiv_mod0)
        have hh_le1 : h ≤ 1 := hbor_step (2 ^ 64) hh_lt (heq_inner ▸ hborW)
        have hble_h : (Nat.beq A 0 || Nat.ble h 1) = true := by
          rw [Nat.ble_eq_true_of_le hh_le1, Bool.or_true]
        rw [hble_h, ite_cond_true] at hbranch0
        exact testCandR2_sound (l := 0) hm_odd hn_eq (by simp [hA0, hm1_zero]) hbranch0

private lemma small_a_bound_r2 {N B a n : ℕ}
    (hNB : N ≤ B) (ha1 : 1 ≤ a) (haN : a < N)
    (h3a : 3 ^ a < 2 ^ (B + 2 - N))
    (hn_lt : n < 2 ^ N) (ha_eq : (riseStep n).1 = a) :
    riseSum 2 n ≤ B := by
  have hctz_a : ctz (n + 1) = a := ha_eq
  obtain ⟨m₁, hm1_def⟩ : ∃ m₁, m₁ = (n + 1) / 2 ^ a := ⟨_, rfl⟩
  have hm_odd : m₁ % 2 = 1 := by
    rw [hm1_def, ← hctz_a]; exact div_two_pow_ctz_odd (by omega)
  have hm_pos : 1 ≤ m₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm_odd
  have hn_eq : n + 1 = 2 ^ a * m₁ := by
    rw [hm1_def, ← hctz_a]; exact (Nat.mul_div_cancel' (two_pow_ctz_dvd (n + 1))).symm
  have hm_lt : m₁ < 2 ^ (N - a) := by
    have hN_split : 2 ^ N = 2 ^ a * 2 ^ (N - a) := by rw [← pow_add]; congr 1; omega
    by_contra hm_ge
    replace hm_ge : 2 ^ (N - a) ≤ m₁ := Nat.le_of_not_lt hm_ge
    have hge_N : 2 ^ N ≤ n + 1 := by rw [hn_eq, hN_split]; exact Nat.mul_le_mul_left _ hm_ge
    have heq_N : n + 1 = 2 ^ N := by omega
    have hctz_N : ctz (2 ^ N) = N := (ctz_unique (q := 1) (by decide) (by simp)).1
    rw [heq_N, hctz_N] at hctz_a
    omega
  have h3m_odd : (3 ^ a * m₁) % 2 = 1 := by rw [Nat.mul_mod, three_pow_odd a, hm_odd]
  have h3a_ge : 3 ≤ 3 ^ a := by
    have : 3 ^ 1 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha1
    simpa using this
  have h3m_ge : 3 ≤ 3 ^ a * m₁ := by nlinarith
  obtain ⟨peak, hpeak_def⟩ : ∃ peak, peak = 3 ^ a * m₁ - 1 := ⟨_, rfl⟩
  obtain ⟨l, hl_def⟩ : ∃ l, l = ctz peak := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := by
    rw [hl_def]
    exact le_ctz_of_two_pow_dvd (by omega) ⟨peak / 2, by omega⟩
  have hn1_eq : 2 ^ l * (riseStep n).2 = peak := by
    have : (riseStep n).2 = peak / 2 ^ l := by
      dsimp only [riseStep]; rw [hctz_a, ← hm1_def, ← hpeak_def, ← hl_def]
    rw [this, hl_def]
    exact Nat.mul_div_cancel' (two_pow_ctz_dvd peak)
  have h2_le_l : 2 ≤ 2 ^ l := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl1
    simpa using this
  have h2n1 : 2 * (riseStep n).2 ≤ peak := by
    rw [← hn1_eq]; exact Nat.mul_le_mul_right _ h2_le_l
  have h2n1p1 : 2 * ((riseStep n).2 + 1) ≤ 3 ^ a * 2 ^ (N - a) := by
    have hm_le : m₁ + 1 ≤ 2 ^ (N - a) := by omega
    have hmul : 3 ^ a * m₁ + 3 ^ a ≤ 3 ^ a * 2 ^ (N - a) := by
      simpa [Nat.mul_add] using Nat.mul_le_mul_left (3 ^ a) hm_le
    omega
  obtain ⟨b, hb_def⟩ : ∃ b, b = (riseStep (riseStep n).2).1 := ⟨_, rfl⟩
  have h2b_le : 2 ^ b ≤ (riseStep n).2 + 1 := by
    have hdvd : 2 ^ b ∣ ((riseStep n).2 + 1) := by rw [hb_def]; exact two_pow_ctz_dvd _
    exact Nat.le_of_dvd (by omega) hdvd
  have hpow_le : 2 ^ (a + b + 1) ≤ 3 ^ a * 2 ^ N := by
    have h1 : 2 ^ (b + 1) ≤ 3 ^ a * 2 ^ (N - a) := by
      rw [pow_succ, mul_comm (2 ^ b) 2]
      exact le_trans (Nat.mul_le_mul_left 2 h2b_le) h2n1p1
    have h2 : 2 ^ a * 2 ^ (b + 1) ≤ 2 ^ a * (3 ^ a * 2 ^ (N - a)) :=
      Nat.mul_le_mul_left (2 ^ a) h1
    have hLHS : 2 ^ a * 2 ^ (b + 1) = 2 ^ (a + b + 1) := (pow_add 2 a (b + 1)).symm
    have hRHS : 2 ^ a * (3 ^ a * 2 ^ (N - a)) = 3 ^ a * (2 ^ a * 2 ^ (N - a)) := by ring
    have hN : 2 ^ a * 2 ^ (N - a) = 2 ^ N := by rw [← pow_add]; congr 1; omega
    rw [hLHS, hRHS, hN] at h2
    exact h2
  have hpow_lt : 2 ^ (a + b + 1) < 2 ^ (B + 2) := by
    have hlt : 3 ^ a * 2 ^ N < 2 ^ (B + 2 - N) * 2 ^ N :=
      (Nat.mul_lt_mul_right (by positivity)).mpr h3a
    have hB : 2 ^ (B + 2 - N) * 2 ^ N = 2 ^ (B + 2) := by rw [← pow_add]; congr 1; omega
    rw [hB] at hlt
    exact lt_of_le_of_lt hpow_le hlt
  have hab_lt : a + b + 1 < B + 2 := by
    by_contra hge
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt hge)
    omega
  dsimp only [riseSum]
  rw [ha_eq, ← hb_def]
  omega

/-- Range validity for 2-rise caps on first-rise range `a_lo < a ≤ a_hi`. -/
def ValidRange2 (N B a_lo a_hi : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N → a_lo < (riseStep n).1 → (riseStep n).1 ≤ a_hi →
    riseSum 2 n ≤ B

theorem validRange2_join {N B a_lo mid a_hi : ℕ}
    (h1 : ValidRange2 N B a_lo mid) (h2 : ValidRange2 N B mid a_hi) :
    ValidRange2 N B a_lo a_hi := by
  intro n hn hN hlo hhi
  by_cases hmid : (riseStep n).1 ≤ mid
  · exact h1 n hn hN hlo hmid
  · exact h2 n hn hN (by omega) hhi

theorem validRange2_to_valid {N B : ℕ} (h : ValidRange2 N B 0 N) : RiseCap.Valid 2 N B := by
  intro n hn_odd hn_lt
  obtain ⟨a, ha_def⟩ : ∃ a, a = (riseStep n).1 := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by rw [ha_def]; exact (riseStep_spec hn_odd).1
  have haN : a ≤ N := by
    have hdvd : 2 ^ a ∣ (n + 1) := by rw [ha_def]; exact two_pow_ctz_dvd (n + 1)
    have hle : 2 ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
    by_contra hgt
    replace hgt : N + 1 ≤ a := Nat.lt_of_not_ge hgt
    have : 2 ^ (N + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hgt
    have : 2 ^ N < 2 ^ (N + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self N)
    omega
  exact h n hn_odd hn_lt (by omega) (by omega)

private lemma checkR2Loop_sound {ctzFuel N B t t1Pow mask128 P maskP : ℕ}
    (hNB : N ≤ B) (ht : t = B + 1 - N) (ht1Pow : t1Pow = 2 ^ (t + 1))
    (hmask128 : mask128 = Nat.sub (Nat.shiftLeft 1 128) 1)
    (hP : P = N + 64) (hmaskP : maskP = 2 ^ P - 1) :
    ∀ (cnt a_cur c k rep m31 car a : ℕ),
    cnt ≤ a_cur → a_cur ≤ N → a_cur < a + cnt → a ≤ a_cur →
    (3 ^ a_cur * c) % 2 ^ P = 1 →
    rep = rep32 k → m31 = mask31 k → car = carry31 k →
    checkR2Loop ctzFuel N B t t1Pow mask128 maskP cnt a_cur c k rep m31 car = true →
    ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N → (riseStep n).1 = a → riseSum 2 n ≤ B := by
  intro cnt
  induction cnt with
  | zero =>
    intro a_cur _ _ _ _ _ a _ _ hgt hle _ _ _ _ _ _ _ _ _
    omega
  | succ cnt' ih =>
    intro a_cur c k rep m31 car a hcnt_le ha_curN hgt hle hinv hrep hm31 hcar hloop n hn_odd hn_lt ha_eq
    dsimp only [checkR2Loop] at hloop
    obtain ⟨A, hA_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨k', hk'_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨rep', hrep'_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨m31', hm31'_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨car', hcar'_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨hbody, hloop⟩ := Bool.and_eq_true_iff.mp hloop
    obtain ⟨c_next, hc_next_def, hloop⟩ := bindB_true_iff.mp hloop
    obtain ⟨a_next, ha_next_def, hrec⟩ := bindB_true_iff.mp hloop
    obtain ⟨hrep', hm31', hcar'⟩ :=
      k_step_invs hrep hm31 hcar hk'_def hrep'_def hm31'_def hcar'_def
    have ha1 : 1 ≤ a := by rw [← ha_eq]; exact (riseStep_spec hn_odd).1
    have ha_cur1 : 1 ≤ a_cur := by omega
    rcases (by omega : a ≤ a_cur - 1 ∨ a = a_cur) with hle' | rfl
    · have ha_next_eq : a_next = a_cur - 1 := by rw [ha_next_def, nat_sub_eq]
      have hinv' : (3 ^ a_next * c_next) % 2 ^ P = 1 := by
        have hland : c_next = (3 * c) % 2 ^ P := by
          have hm : maskP = Nat.sub (Nat.shiftLeft 1 P) 1 := by
            rw [hmaskP, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
          rw [hc_next_def, hm, land_mask_eq_mod, nat_mul_eq]
        rw [hland, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have : 3 ^ a_next * (3 * c) = 3 ^ a_cur * c := by
          have hsucc : a_cur = a_next + 1 := by omega
          conv_rhs => rw [hsucc, pow_succ]
          ring
        rw [this, hinv]
      exact ih a_next c_next k' rep' m31' car' a (by omega) (by omega) (by omega) (by omega)
        hinv' hrep' hm31' hcar' hrec n hn_odd hn_lt ha_eq
    · cases hskip : (Nat.ble a (Nat.add t 1) && Nat.blt a N && Nat.blt (Nat.pow 3 a) t1Pow)
      · rw [hskip, ite_cond_false] at hbody
        obtain ⟨h, hh_def, hbody⟩ := bindB_true_iff.mp hbody
        obtain ⟨h01, hbranch_swar⟩ := Bool.and_eq_true_iff.mp hbody
        obtain ⟨hbranch0, hbranch_mid⟩ := Bool.and_eq_true_iff.mp h01
        by_cases hA0 : A = 0
        · have haN : a = N := by rw [nat_sub_eq] at hA_def; omega
          have hctz_a : ctz (n + 1) = N := ha_eq.trans haN
          have hm_odd : ((n + 1) / 2 ^ N) % 2 = 1 := by
            rw [← hctz_a]; exact div_two_pow_ctz_odd (by omega)
          have hn_eq : n + 1 = 2 ^ N * ((n + 1) / 2 ^ N) := by
            rw [← hctz_a]; exact (Nat.mul_div_cancel' (two_pow_ctz_dvd (n + 1))).symm
          have hm1_eq : (n + 1) / 2 ^ N = 1 := by
            have hm_pos : 1 ≤ (n + 1) / 2 ^ N := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm_odd
            have hle_m : 2 ^ N * ((n + 1) / 2 ^ N) ≤ 2 ^ N * 1 := by omega
            have := Nat.le_of_mul_le_mul_left hle_m (by positivity)
            omega
          rw [hA0, haN] at hbranch0
          simp only [Nat.beq_refl, Bool.true_or, ↓reduceIte] at hbranch0
          exact testCandR2_sound (A := 0) (l := 0) hm_odd hn_eq (by simp [hm1_eq]) hbranch0
        · have hA_beq_f : Nat.beq A 0 = false :=
            Bool.eq_false_iff.mpr fun hh => hA0 (Nat.eq_of_beq_eq_true hh)
          rw [hA_beq_f, ite_cond_false] at hbranch_mid
          obtain ⟨lim1, hlim1_def, hbranch_mid⟩ := bindB_true_iff.mp hbranch_mid
          obtain ⟨c_win, hc_win_def, hbranch_mid⟩ := bindB_true_iff.mp hbranch_mid
          obtain ⟨c_lo, hc_lo_def, hbranch_mid⟩ := bindB_true_iff.mp hbranch_mid
          obtain ⟨hsmall, hmid⟩ := Bool.and_eq_true_iff.mp hbranch_mid
          have hlim1_eq : lim1 = min 63 A := by
            rw [hlim1_def]
            cases hble : Nat.ble 63 A
            · rw [ite_cond_false]
              have : ¬ 63 ≤ A := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
              omega
            · rw [ite_cond_true]
              have := Nat.le_of_ble_eq_true hble; omega
          have hc_win_eq : c_win = (c / 2 ^ (A - lim1)) % 2 ^ 128 := by
            rw [hc_win_def, hmask128, land_mask_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow,
              nat_sub_eq]
          by_contra hgt_B
          have hgeB1 : B + 1 ≤ riseSum 2 n := Nat.lt_of_not_ge hgt_B
          have hA_sub : A = N - a := by rw [hA_def, nat_sub_eq]
          have ha_ltN : a < N := by omega
          obtain ⟨m₁, l, hl1, hm_odd, hm_lt, hn_eq, hcong⟩ :=
            checkR2_extract_cong hNB ht hP ha1 ha_ltN hA_sub hinv hn_lt ha_eq hgeB1
          have hh_eq : h = (c / 2 ^ A) % 2 ^ 64 := by
            rw [hh_def, land_m64_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow]
          have hrs := checkR2_dispatch hA0 hlim1_eq hc_win_eq hc_lo_def hh_eq hrep' hm31' hcar'
            hl1 hm_odd hm_lt hn_eq hcong hbranch0 hsmall hmid hbranch_swar
          exact hgt_B hrs
      · obtain ⟨hab, h3a_blt⟩ := Bool.and_eq_true_iff.mp hskip
        obtain ⟨_, ha_blt⟩ := Bool.and_eq_true_iff.mp hab
        have ha_ltN : a < N := Nat.le_of_ble_eq_true ha_blt
        have h3a_lt : 3 ^ a < 2 ^ (B + 2 - N) := by
          have h1 : Nat.pow 3 a < t1Pow := Nat.le_of_ble_eq_true h3a_blt
          rw [nat_pow_eq, ht1Pow] at h1
          have ht1 : t + 1 = B + 2 - N := by omega
          rwa [ht1] at h1
        exact small_a_bound_r2 hNB ha1 ha_ltN h3a_lt hn_lt ha_eq

theorem checkR2Range_sound {N B a_lo a_hi : ℕ} (h : checkR2Range N B a_lo a_hi = true) :
    ValidRange2 N B a_lo a_hi := by
  dsimp only [checkR2Range] at h
  obtain ⟨hbounds, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hbounds, hhiN⟩ := Bool.and_eq_true_iff.mp hbounds
  obtain ⟨hbounds, hlohi⟩ := Bool.and_eq_true_iff.mp hbounds
  obtain ⟨_, hNB⟩ := Bool.and_eq_true_iff.mp hbounds
  have hNB' : N ≤ B := Nat.le_of_ble_eq_true hNB
  have hlohi' : a_lo ≤ a_hi := Nat.le_of_ble_eq_true hlohi
  have hhiN' : a_hi ≤ N := Nat.le_of_ble_eq_true hhiN
  obtain ⟨t, ht_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨t1Pow, ht1Pow_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨mask128, hmask128_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨P, hP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨ctzFuel, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨cnt, hcnt_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskP, hmaskP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨c_init, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨k_init, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨rep_init, hrep_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨m31_init, hm31_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨car_init, hcar_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hinv_beq, hloop⟩ := Bool.and_eq_true_iff.mp h
  have ht_eq : t = B + 1 - N := by rw [ht_def, nat_sub_eq, nat_add_eq]
  have ht1Pow_eq : t1Pow = 2 ^ (t + 1) := by
    rw [ht1Pow_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq]
  have hP_eq : P = N + 64 := by rw [hP_def, nat_add_eq]
  have hcnt_eq : cnt = a_hi - a_lo := by rw [hcnt_def, nat_sub_eq]
  have hmaskP_eq : maskP = 2 ^ P - 1 := by
    rw [hmaskP_def, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hinv : (3 ^ a_hi * c_init) % 2 ^ P = 1 := by
    have h1 := Nat.eq_of_beq_eq_true hinv_beq
    rw [hmaskP_def, land_mask_eq_mod, nat_mul_eq, nat_pow_eq] at h1
    exact h1
  intro n hn_odd hn_lt ha_gt ha_le
  exact checkR2Loop_sound hNB' ht_eq ht1Pow_eq hmask128_def hP_eq hmaskP_eq
    cnt a_hi c_init k_init rep_init m31_init car_init
    (riseStep n).1 (by omega) hhiN' (by omega) ha_le hinv hrep_def hm31_def hcar_def hloop
    n hn_odd hn_lt rfl

/-- Soundness of the in-kernel 2-rise certificate checker `checkR2`. -/
theorem checkR2_sound {N B : ℕ} (h : checkR2 N B = true) : RiseCap.Valid 2 N B :=
  validRange2_to_valid (checkR2Range_sound h)

/-! ## Part 5: 3-Rise Meet-in-the-Middle Engine (`B16` Radix Sort + Two-Pointer Scan) -/

/-- Even-fall exponent following the odd rise from `n`. -/
def fallExp (n : ℕ) : ℕ :=
  let k := ctz (n + 1)
  ctz (3 ^ k * ((n + 1) / 2 ^ k) - 1)

lemma riseStep_algebra {n : ℕ} (hn : n % 2 = 1) :
    let a := (riseStep n).1
    let n' := (riseStep n).2
    let l := fallExp n
    let m := (n + 1) / 2 ^ a
    1 ≤ a ∧ 1 ≤ l ∧ m % 2 = 1 ∧ n' % 2 = 1 ∧
      n + 1 = 2 ^ a * m ∧ 2 ^ l * n' + 1 = 3 ^ a * m := by
  dsimp only [riseStep, fallExp]
  set a := ctz (n + 1)
  set m := (n + 1) / 2 ^ a
  have ha1 : 1 ≤ a := by
    have : 2 ^ 1 ∣ (n + 1) := ⟨(n + 1) / 2, by omega⟩
    exact le_ctz_of_two_pow_dvd (by omega) this
  have hm_odd : m % 2 = 1 := div_two_pow_ctz_odd (by omega)
  have hn_eq : n + 1 = 2 ^ a * m := (Nat.mul_div_cancel' (two_pow_ctz_dvd (n + 1))).symm
  have h3_odd : 3 ^ a % 2 = 1 := three_pow_odd a
  have h3m_odd : (3 ^ a * m) % 2 = 1 := by rw [Nat.mul_mod, h3_odd, hm_odd]
  have h3m_ge : 3 ≤ 3 ^ a * m := by
    have h3a : 3 ^ 1 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha1
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm_odd
    nlinarith
  set peak := 3 ^ a * m - 1
  have hpeak_pos : 0 < peak := by dsimp only [peak]; omega
  have hpeak_even : peak % 2 = 0 := by dsimp only [peak]; omega
  set l := ctz peak
  have hl1 : 1 ≤ l := by
    have : 2 ^ 1 ∣ peak := ⟨peak / 2, by omega⟩
    exact le_ctz_of_two_pow_dvd hpeak_pos this
  have hn'_odd : (peak / 2 ^ l) % 2 = 1 := div_two_pow_ctz_odd hpeak_pos
  have hpeak_eq : 2 ^ l * (peak / 2 ^ l) = peak := Nat.mul_div_cancel' (two_pow_ctz_dvd peak)
  refine ⟨ha1, hl1, hm_odd, hn'_odd, hn_eq, ?_⟩
  omega

/-- Total computable Hensel inverse `m⁻¹ mod 2^P` for odd `m` (used solely in specifications). -/
def pureInvOdd (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | P + 2 =>
    let c := pureInvOdd m (P + 1)
    if (m * c) % 2 ^ (P + 2) = 1 then c else c + 2 ^ (P + 1)

lemma pureInvOdd_spec {m : ℕ} (hm : m % 2 = 1) : ∀ P, 1 ≤ P →
    (m * pureInvOdd m P) % 2 ^ P = 1 ∧ pureInvOdd m P < 2 ^ P
  | 0, hP => by omega
  | 1, _ => by
    simp only [pureInvOdd, pow_one, mul_one]
    exact ⟨hm, by decide⟩
  | P + 2, _ => by
    obtain ⟨hmod, hlt⟩ := pureInvOdd_spec hm (P + 1) (by omega)
    dsimp only [pureInvOdd]
    set c := pureInvOdd m (P + 1)
    have hpow : 2 ^ (P + 2) = 2 ^ (P + 1) * 2 := by rw [pow_succ]
    have hP1_ge2 : 2 ≤ 2 ^ (P + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (P + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    split_ifs with h1
    · exact ⟨h1, by omega⟩
    · refine ⟨?_, by omega⟩
      set r := (m * c) % 2 ^ (P + 2)
      have hr_lt : r < 2 ^ (P + 1) * 2 := by rw [← hpow]; exact Nat.mod_lt _ (by positivity)
      have hr_mod : r % 2 ^ (P + 1) = 1 := by
        dsimp only [r]
        rw [Nat.mod_mod_of_dvd _ ⟨2, hpow⟩, hmod]
      have hr_div := Nat.div_add_mod r (2 ^ (P + 1))
      set q := r / 2 ^ (P + 1)
      have hq_lt : q < 2 := Nat.div_lt_of_lt_mul hr_lt
      have hr_eq : r = 2 ^ (P + 1) + 1 := by
        rcases (fun (q' : ℕ) (hq : q' < 2) => (by omega : q' = 0 ∨ q' = 1)) q hq_lt with hq0 | hq1
        · exfalso
          rw [hq0, hr_mod, mul_zero, zero_add] at hr_div
          exact h1 hr_div.symm
        · rw [hq1, hr_mod, mul_one] at hr_div
          exact hr_div.symm
      have hm_split : m = 1 + 2 * (m / 2) := by omega
      have hexp : m * (c + 2 ^ (P + 1)) = (m * c + 2 ^ (P + 1)) + 2 ^ (P + 2) * (m / 2) := by
        calc m * (c + 2 ^ (P + 1)) = m * c + 2 ^ (P + 1) * m := by ring
          _ = m * c + 2 ^ (P + 1) * (1 + 2 * (m / 2)) := by rw [← hm_split]
          _ = (m * c + 2 ^ (P + 1)) + (2 ^ (P + 1) * 2) * (m / 2) := by ring
          _ = (m * c + 2 ^ (P + 1)) + 2 ^ (P + 2) * (m / 2) := by rw [← hpow]
      rw [hexp, Nat.add_mul_mod_self_left, Nat.add_mod (m * c) (2 ^ (P + 1)),
        show (m * c) % 2 ^ (P + 2) = r from rfl, hr_eq,
        Nat.mod_eq_of_lt (by omega : 2 ^ (P + 1) < 2 ^ (P + 2))]
      have hsum : 2 ^ (P + 1) + 1 + 2 ^ (P + 1) = 1 + 2 ^ (P + 2) * 1 := by omega
      rw [hsum, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)

lemma inv_odd_unique {m P c₁ c₂ : ℕ} (h1 : (m * c₁) % 2 ^ P = 1) (h2 : (m * c₂) % 2 ^ P = 1) :
    c₁ % 2 ^ P = c₂ % 2 ^ P := by
  calc c₁ % 2 ^ P = (c₁ * 1) % 2 ^ P := by rw [mul_one]
    _ = (c₁ * ((m * c₂) % 2 ^ P)) % 2 ^ P := by rw [h2]
    _ = (c₁ * (m * c₂)) % 2 ^ P := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((m * c₁) * c₂) % 2 ^ P := by
      have : c₁ * (m * c₂) = (m * c₁) * c₂ := by ring
      rw [this]
    _ = (((m * c₁) % 2 ^ P) * c₂) % 2 ^ P := by
      rw [Nat.mul_mod ((m * c₁) % 2 ^ P) c₂, Nat.mod_mod, ← Nat.mul_mod]
    _ = (1 * c₂) % 2 ^ P := by rw [h1]
    _ = c₂ % 2 ^ P := by rw [one_mul]

lemma add_right_mod_cancel {x y z M : ℕ} (hM : 1 ≤ M) (h : (x + z) % M = (y + z) % M) :
    x % M = y % M := by
  have hzM : z + z * (M - 1) = M * z := by
    cases M with
    | zero => omega
    | succ M' => simp; ring
  calc x % M = (x + M * z) % M := (Nat.add_mul_mod_self_left x M z).symm
    _ = ((x + z) + z * (M - 1)) % M := by rw [← hzM, add_assoc]
    _ = (((x + z) % M) + (z * (M - 1)) % M) % M := Nat.add_mod _ _ M
    _ = (((y + z) % M) + (z * (M - 1)) % M) % M := by rw [h]
    _ = ((y + z) + z * (M - 1)) % M := (Nat.add_mod _ _ M).symm
    _ = (y + M * z) % M := by rw [add_assoc, hzM]
    _ = y % M := Nat.add_mul_mod_self_left y M z

lemma ua_pos_of_inv {a P c : ℕ} (haP : a < P) (hinv : (3 ^ a * c) % 2 ^ P = 1) :
    1 ≤ (2 ^ a * c) % 2 ^ P := by
  by_contra h0
  have hz : (2 ^ a * c) % 2 ^ P = 0 := by omega
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hz
  have hsplit : P = a + 1 + (P - a - 1) := by omega
  rw [hsplit, pow_add, pow_succ, mul_assoc, mul_assoc] at hq
  have hc_even : c = 2 * (2 ^ (P - a - 1) * q) :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a) hq
  have hdvd2 : 2 ∣ 2 ^ P := by
    have : 2 ^ 1 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
    exact ⟨2 ^ (P - 1), by conv_lhs => rw [show P = 1 + (P - 1) by omega, pow_add, pow_one]⟩
  have hmod2 : (3 ^ a * c) % 2 = 1 % 2 := by
    rw [← Nat.mod_mod_of_dvd (3 ^ a * c) hdvd2, hinv]
  rw [hc_even] at hmod2
  have : (3 ^ a * (2 * (2 ^ (P - a - 1) * q))) % 2 = 0 := by
    have : 3 ^ a * (2 * (2 ^ (P - a - 1) * q)) = 2 * (3 ^ a * (2 ^ (P - a - 1) * q)) := by ring
    rw [this]; omega
  omega

/-- Small-`s` analytical bound for `r = 3`: if `a < N` and `3^(a + b) < 2^(B + 3 - N)`,
then `riseSum 3 n ≤ B`. -/
lemma small_s_bound_r3 {N B n : ℕ} (hNB : N ≤ B) (hn_odd : n % 2 = 1) (hn_lt : n < 2 ^ N)
    (ha_lt : (riseStep n).1 < N)
    (h3s : 3 ^ ((riseStep n).1 + (riseStep (riseStep n).2).1) < 2 ^ (B + 3 - N)) :
    riseSum 3 n ≤ B := by
  obtain ⟨ha1, hl1, hm1_odd, hn1_odd, hn_eq, hp1⟩ := riseStep_algebra hn_odd
  set a := (riseStep n).1
  set n₁ := (riseStep n).2
  set l := fallExp n
  set m₁ := (n + 1) / 2 ^ a
  obtain ⟨hb1, hd1, hm2_odd, hn2_odd, hn1_eq, hp2⟩ := riseStep_algebra hn1_odd
  set b := (riseStep n₁).1
  set n₂ := (riseStep n₁).2
  set d := fallExp n₁
  set m₂ := (n₁ + 1) / 2 ^ b
  obtain ⟨hg1, _, hm3_odd, _, hn2_eq, _⟩ := riseStep_algebra hn2_odd
  set g := (riseStep n₂).1
  set m₃ := (n₂ + 1) / 2 ^ g
  have hn1_lt : n + 1 < 2 ^ N := by
    by_contra hge
    have heqN : n + 1 = 2 ^ N := by omega
    have hdvdN : 2 ^ N ∣ (n + 1) := ⟨1, by omega⟩
    have hN_le : N ≤ a := le_ctz_of_two_pow_dvd (by omega) hdvdN
    omega
  have hm1_le : m₁ + 1 ≤ 2 ^ (N - a) := by
    have hpowN : 2 ^ N = 2 ^ a * 2 ^ (N - a) := by rw [← pow_add]; congr 1; omega
    rw [hn_eq, hpowN] at hn1_lt
    have := Nat.lt_of_mul_lt_mul_left hn1_lt
    omega
  have h2l : 2 ≤ 2 ^ l := by
    have : 2 ^ 1 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl1; omega
  have h3a : 3 ≤ 3 ^ a := by
    have : 3 ^ 1 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha1; omega
  have hstep1 : 2 * (n₁ + 1) + 2 ≤ 3 ^ a * 2 ^ (N - a) := by
    have hln1 : 2 * n₁ + 1 ≤ 3 ^ a * m₁ := by
      have : 2 * n₁ ≤ 2 ^ l * n₁ := Nat.mul_le_mul_right n₁ h2l
      omega
    have hmul1 : 3 ^ a * (m₁ + 1) ≤ 3 ^ a * 2 ^ (N - a) := Nat.mul_le_mul_left (3 ^ a) hm1_le
    linarith
  have hstep2 : 2 ^ (b + 1) * (3 ^ b * m₂) + 2 * 3 ^ b ≤ 3 ^ (a + b) * 2 ^ (N - a) := by
    have hsub1 : 2 ^ (b + 1) * m₂ + 2 ≤ 3 ^ a * 2 ^ (N - a) := by
      have : 2 * (n₁ + 1) = 2 ^ (b + 1) * m₂ := by rw [hn1_eq, pow_succ]; ring
      omega
    have hmulb := Nat.mul_le_mul_right (3 ^ b) hsub1
    have hL : (2 ^ (b + 1) * m₂ + 2) * 3 ^ b = 2 ^ (b + 1) * (3 ^ b * m₂) + 2 * 3 ^ b := by ring
    have hR : 3 ^ a * 2 ^ (N - a) * 3 ^ b = 3 ^ (a + b) * 2 ^ (N - a) := by rw [pow_add]; ring
    omega
  have h2d : 2 ≤ 2 ^ d := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1; omega
  have h2b_le_3b : 2 ^ (b + 1) ≤ 2 * 3 ^ b := by
    have hle : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by decide) b
    rw [pow_succ]; omega
  have hstep3 : 2 ^ (b + 2) * (n₂ + 1) ≤ 3 ^ (a + b) * 2 ^ (N - a) := by
    have hdn2 : 2 * (n₂ + 1) ≤ 3 ^ b * m₂ + 1 := by
      have : 2 * n₂ ≤ 2 ^ d * n₂ := Nat.mul_le_mul_right n₂ h2d
      omega
    have hmul2 := Nat.mul_le_mul_left (2 ^ (b + 1)) hdn2
    have hL : 2 ^ (b + 1) * (2 * (n₂ + 1)) = 2 ^ (b + 2) * (n₂ + 1) := by
      have : b + 2 = (b + 1) + 1 := by omega
      rw [this, pow_succ]; ring
    have hR : 2 ^ (b + 1) * (3 ^ b * m₂ + 1) = 2 ^ (b + 1) * (3 ^ b * m₂) + 2 ^ (b + 1) := by ring
    omega
  have hm3_pos : 1 ≤ m₃ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm3_odd
  have hg_le : 2 ^ g ≤ n₂ + 1 := by
    rw [hn2_eq]; exact Nat.le_mul_of_pos_right (2 ^ g) hm3_pos
  have hstep4 : 2 ^ (a + b + g + 2) < 2 ^ (B + 3) := by
    have hbg : 2 ^ (b + 2) * 2 ^ g ≤ 3 ^ (a + b) * 2 ^ (N - a) :=
      Nat.le_trans (Nat.mul_le_mul_left (2 ^ (b + 2)) hg_le) hstep3
    have hmula := Nat.mul_le_mul_left (2 ^ a) hbg
    have hLa : 2 ^ a * (2 ^ (b + 2) * 2 ^ g) = 2 ^ (a + b + g + 2) := by
      rw [← mul_assoc, ← pow_add, ← pow_add]; congr 1; omega
    have hRa : 2 ^ a * (3 ^ (a + b) * 2 ^ (N - a)) = 3 ^ (a + b) * 2 ^ N := by
      have : 2 ^ a * 2 ^ (N - a) = 2 ^ N := by rw [← pow_add]; congr 1; omega
      calc 2 ^ a * (3 ^ (a + b) * 2 ^ (N - a)) = 3 ^ (a + b) * (2 ^ a * 2 ^ (N - a)) := by ring
        _ = 3 ^ (a + b) * 2 ^ N := by rw [this]
    rw [hLa, hRa] at hmula
    have hltR : 3 ^ (a + b) * 2 ^ N < 2 ^ (B + 3 - N) * 2 ^ N :=
      Nat.mul_lt_mul_of_pos_right h3s (by positivity)
    have hpowB : 2 ^ (B + 3 - N) * 2 ^ N = 2 ^ (B + 3) := by rw [← pow_add]; congr 1; omega
    omega
  have hexp_lt : a + b + g + 2 < B + 3 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hstep4
  have hrs_eq : riseSum 3 n = a + b + g := by
    change a + (b + (g + 0)) = a + b + g
    omega
  omega

/-- Fundamental 2-adic 3-rise congruence identity: if `n` is odd and `a, l, b, d, g` are its
first three rise/fall parameters, then modulo any `2^M` with `M ≤ P` and `M ≤ a + b + g + l + d`:
`(n + 2^l * u_a + 2^(l + d) * u_s) % 2^M = (v_a + 2^l * u_s) % 2^M`. -/
lemma r3_extract_cong {n P M c_a c_s : ℕ} (hn_odd : n % 2 = 1)
    (hMP : M ≤ P)
    (hMag : M ≤ (riseStep n).1 + (riseStep (riseStep n).2).1 +
      (riseStep (riseStep (riseStep n).2).2).1 + fallExp n + fallExp (riseStep n).2)
    (hca : (3 ^ (riseStep n).1 * c_a) % 2 ^ P = 1)
    (hcs : (3 ^ ((riseStep n).1 + (riseStep (riseStep n).2).1) * c_s) % 2 ^ P = 1)
    (hua_pos : 1 ≤ (2 ^ (riseStep n).1 * c_a) % 2 ^ P) :
    let a := (riseStep n).1
    let l := fallExp n
    let b := (riseStep (riseStep n).2).1
    let d := fallExp (riseStep n).2
    let s := a + b
    let u_a := (2 ^ a * c_a) % 2 ^ P
    let v_a := u_a - 1
    let u_s := (2 ^ s * c_s) % 2 ^ P
    (n + 2 ^ l * u_a + 2 ^ (l + d) * u_s) % 2 ^ M = (v_a + 2 ^ l * u_s) % 2 ^ M := by
  obtain ⟨_, _, _, hn1_odd, hn_eq, hp1⟩ := riseStep_algebra hn_odd
  set a := (riseStep n).1
  set n₁ := (riseStep n).2
  set l := fallExp n
  set m₁ := (n + 1) / 2 ^ a
  obtain ⟨_, _, _, hn2_odd, hn1_eq, hp2⟩ := riseStep_algebra hn1_odd
  set b := (riseStep n₁).1
  set n₂ := (riseStep n₁).2
  set d := fallExp n₁
  set m₂ := (n₁ + 1) / 2 ^ b
  obtain ⟨_, _, _, _, hn2_eq, _⟩ := riseStep_algebra hn2_odd
  set g := (riseStep n₂).1
  set m₃ := (n₂ + 1) / 2 ^ g
  set s := a + b
  set u_a := (2 ^ a * c_a) % 2 ^ P
  set v_a := u_a - 1
  set u_s := (2 ^ s * c_s) % 2 ^ P
  dsimp only
  have hpoly : 3 ^ s * m₁ + 2 ^ l * 3 ^ b + 2 ^ (l + b + d) =
      2 ^ (l + b + d + g) * m₃ + 2 ^ (l + b) + 3 ^ b := by
    have h1 : 3 ^ s * m₁ + 2 ^ l * 3 ^ b = 2 ^ (l + b + d) * n₂ + 2 ^ (l + b) + 3 ^ b := by
      calc 3 ^ s * m₁ + 2 ^ l * 3 ^ b
          = 3 ^ b * (3 ^ a * m₁) + 2 ^ l * 3 ^ b := by dsimp only [s]; rw [pow_add]; ring
        _ = 3 ^ b * (2 ^ l * n₁ + 1) + 2 ^ l * 3 ^ b := by rw [← hp1]
        _ = 3 ^ b * (2 ^ l * (n₁ + 1)) + 3 ^ b := by ring
        _ = 3 ^ b * (2 ^ (l + b) * m₂) + 3 ^ b := by rw [hn1_eq, pow_add]; ring
        _ = 2 ^ (l + b) * (3 ^ b * m₂) + 3 ^ b := by ring
        _ = 2 ^ (l + b) * (2 ^ d * n₂ + 1) + 3 ^ b := by rw [← hp2]
        _ = 2 ^ (l + b + d) * n₂ + 2 ^ (l + b) + 3 ^ b := by rw [pow_add]; ring
    calc 3 ^ s * m₁ + 2 ^ l * 3 ^ b + 2 ^ (l + b + d)
        = 2 ^ (l + b + d) * (n₂ + 1) + 2 ^ (l + b) + 3 ^ b := by rw [h1]; ring
      _ = 2 ^ (l + b + d + g) * m₃ + 2 ^ (l + b) + 3 ^ b := by rw [hn2_eq, pow_add]; ring
  have hdvdMP : 2 ^ M ∣ 2 ^ P := Nat.pow_dvd_pow 2 hMP
  have hcb_eq : (3 ^ b * c_s) % 2 ^ P = c_a % 2 ^ P := by
    apply inv_odd_unique _ hca
    have : 3 ^ a * (3 ^ b * c_s) = 3 ^ s * c_s := by dsimp only [s]; rw [pow_add]; ring
    rw [this, hcs]
  have hua_cb : (2 ^ a * (3 ^ b * c_s)) % 2 ^ M = u_a % 2 ^ M := by
    rw [← Nat.mod_mod_of_dvd _ hdvdMP, ← Nat.mod_mod_of_dvd u_a hdvdMP]
    dsimp only [u_a]
    rw [Nat.mod_mod, Nat.mul_mod (2 ^ a) (3 ^ b * c_s), hcb_eq, ← Nat.mul_mod]
  have hus_mod : (2 ^ s * c_s) % 2 ^ M = u_s % 2 ^ M := by
    dsimp only [u_s]
    rw [Nat.mod_mod_of_dvd _ hdvdMP]
  have hcs_mod : (3 ^ s * c_s) % 2 ^ M = 1 % 2 ^ M := by
    rw [← Nat.mod_mod_of_dvd _ hdvdMP, hcs]
  have hmul := congrArg (fun x => (x * (2 ^ a * c_s)) % 2 ^ M) hpoly
  change ((3 ^ s * m₁ + 2 ^ l * 3 ^ b + 2 ^ (l + b + d)) * (2 ^ a * c_s)) % 2 ^ M =
    ((2 ^ (l + b + d + g) * m₃ + 2 ^ (l + b) + 3 ^ b) * (2 ^ a * c_s)) % 2 ^ M at hmul
  have hL_id : (3 ^ s * m₁ + 2 ^ l * 3 ^ b + 2 ^ (l + b + d)) * (2 ^ a * c_s) =
      (3 ^ s * c_s) * (2 ^ a * m₁) + 2 ^ l * (2 ^ a * (3 ^ b * c_s)) +
        2 ^ (l + d) * (2 ^ s * c_s) := by
    have hp_lbd : 2 ^ (l + b + d) * 2 ^ a = 2 ^ (l + d) * 2 ^ s := by
      dsimp only [s]; rw [← pow_add, ← pow_add]; congr 1; omega
    calc (3 ^ s * m₁ + 2 ^ l * 3 ^ b + 2 ^ (l + b + d)) * (2 ^ a * c_s)
        = (3 ^ s * c_s) * (2 ^ a * m₁) + 2 ^ l * (2 ^ a * (3 ^ b * c_s)) +
            (2 ^ (l + b + d) * 2 ^ a) * c_s := by ring
      _ = (3 ^ s * c_s) * (2 ^ a * m₁) + 2 ^ l * (2 ^ a * (3 ^ b * c_s)) +
            2 ^ (l + d) * (2 ^ s * c_s) := by rw [hp_lbd]; ring
  have hR_id : (2 ^ (l + b + d + g) * m₃ + 2 ^ (l + b) + 3 ^ b) * (2 ^ a * c_s) =
      2 ^ (a + b + g + l + d) * (m₃ * c_s) + 2 ^ l * (2 ^ s * c_s) +
        (2 ^ a * (3 ^ b * c_s)) := by
    have hp1' : 2 ^ (l + b + d + g) * 2 ^ a = 2 ^ (a + b + g + l + d) := by
      rw [← pow_add]; congr 1; omega
    have hp2' : 2 ^ (l + b) * 2 ^ a = 2 ^ l * 2 ^ s := by
      dsimp only [s]; rw [← pow_add, ← pow_add]; congr 1; omega
    calc (2 ^ (l + b + d + g) * m₃ + 2 ^ (l + b) + 3 ^ b) * (2 ^ a * c_s)
        = (2 ^ (l + b + d + g) * 2 ^ a) * (m₃ * c_s) + (2 ^ (l + b) * 2 ^ a) * c_s +
            (2 ^ a * (3 ^ b * c_s)) := by ring
      _ = 2 ^ (a + b + g + l + d) * (m₃ * c_s) + 2 ^ l * (2 ^ s * c_s) +
            (2 ^ a * (3 ^ b * c_s)) := by rw [hp1', hp2']; ring
  rw [hL_id, hR_id, ← hn_eq] at hmul
  have hL_mod : ((3 ^ s * c_s) * (n + 1) + 2 ^ l * (2 ^ a * (3 ^ b * c_s)) +
      2 ^ (l + d) * (2 ^ s * c_s)) % 2 ^ M =
      ((n + 2 ^ l * u_a + 2 ^ (l + d) * u_s) + 1) % 2 ^ M := by
    have t1 : ((3 ^ s * c_s) * (n + 1)) % 2 ^ M = (n + 1) % 2 ^ M := by
      rw [Nat.mul_mod, hcs_mod, ← Nat.mul_mod, one_mul]
    have t2 : (2 ^ l * (2 ^ a * (3 ^ b * c_s))) % 2 ^ M = (2 ^ l * u_a) % 2 ^ M := by
      rw [Nat.mul_mod, hua_cb, ← Nat.mul_mod]
    have t3 : (2 ^ (l + d) * (2 ^ s * c_s)) % 2 ^ M = (2 ^ (l + d) * u_s) % 2 ^ M := by
      rw [Nat.mul_mod, hus_mod, ← Nat.mul_mod]
    rw [Nat.add_mod, Nat.add_mod ((3 ^ s * c_s) * (n + 1)), t1, t2, t3,
      ← Nat.add_mod (n + 1) (2 ^ l * u_a), ← Nat.add_mod]
    congr 1; ring
  have hR_mod : (2 ^ (a + b + g + l + d) * (m₃ * c_s) + 2 ^ l * (2 ^ s * c_s) +
      (2 ^ a * (3 ^ b * c_s))) % 2 ^ M = ((v_a + 2 ^ l * u_s) + 1) % 2 ^ M := by
    have t0 : (2 ^ (a + b + g + l + d) * (m₃ * c_s)) % 2 ^ M = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 hMag) (dvd_mul_right _ _))
    have t2 : (2 ^ l * (2 ^ s * c_s)) % 2 ^ M = (2 ^ l * u_s) % 2 ^ M := by
      rw [Nat.mul_mod, hus_mod, ← Nat.mul_mod]
    have hva1 : u_a = v_a + 1 := by omega
    rw [Nat.add_mod, Nat.add_mod (2 ^ (a + b + g + l + d) * _), t0, zero_add, Nat.mod_mod,
      t2, hua_cb, ← Nat.add_mod, hva1]
    congr 1; ring
  rw [hL_mod, hR_mod] at hmul
  exact add_right_mod_cancel (Nat.one_le_pow M 2 (by decide)) hmul

lemma two_pow_mul_inv_mod_zero {k l N P c : ℕ} (hNP : N ≤ P) (hkl : N ≤ k + l) :
    (2 ^ l * ((2 ^ k * c) % 2 ^ P)) % 2 ^ N = 0 := by
  have hdvd : 2 ^ N ∣ 2 ^ P := Nat.pow_dvd_pow 2 hNP
  have h1 : ((2 ^ k * c) % 2 ^ P) % 2 ^ N = (2 ^ k * c) % 2 ^ N := Nat.mod_mod_of_dvd _ hdvd
  rw [Nat.mul_mod, h1, ← Nat.mul_mod]
  have h2 : 2 ^ l * (2 ^ k * c) = 2 ^ (k + l) * c := by rw [pow_add]; ring
  rw [h2]
  exact Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.pow_dvd_pow 2 hkl) (dvd_mul_right _ _))

/-- When `N ≤ a + l`, `n` is uniquely determined modulo `2^N` as `v_a % 2^N`. -/
lemma r3_large_al {N B P n c_a : ℕ} (hNB : N ≤ B) (hn_odd : n % 2 = 1) (hn_lt : n < 2 ^ N)
    (hgeB1 : B + 1 ≤ riseSum 3 n) (haP : (riseStep n).1 < P) (hNP : N ≤ P)
    (hal : N ≤ (riseStep n).1 + fallExp n)
    (hca : (3 ^ (riseStep n).1 * c_a) % 2 ^ P = 1) :
    n = (((2 ^ (riseStep n).1 * c_a) % 2 ^ P) - 1) % 2 ^ N := by
  set a := (riseStep n).1
  set l := fallExp n
  set b := (riseStep (riseStep n).2).1
  set d := fallExp (riseStep n).2
  set g := (riseStep (riseStep (riseStep n).2).2).1
  set s := a + b
  set P' := max P (s + 1)
  have hPP' : P ≤ P' := le_max_left P (s + 1)
  have h1P' : 1 ≤ P' := by omega
  set c_a' := pureInvOdd (3 ^ a) P'
  set c_s' := pureInvOdd (3 ^ s) P'
  have hca' : (3 ^ a * c_a') % 2 ^ P' = 1 := (pureInvOdd_spec (three_pow_odd a) P' h1P').1
  have hcs' : (3 ^ s * c_s') % 2 ^ P' = 1 := (pureInvOdd_spec (three_pow_odd s) P' h1P').1
  have hua'_pos : 1 ≤ (2 ^ a * c_a') % 2 ^ P' := ua_pos_of_inv (by omega) hca'
  have hrs_eq : riseSum 3 n = a + b + g := by
    change a + (b + (g + 0)) = a + b + g; omega
  have hcong := r3_extract_cong hn_odd (M := N) (P := P') (by omega) (by omega) hca' hcs' hua'_pos
  dsimp only at hcong
  have hz1 : (2 ^ l * ((2 ^ a * c_a') % 2 ^ P')) % 2 ^ N = 0 :=
    two_pow_mul_inv_mod_zero (by omega) hal
  have hz2 : (2 ^ (l + d) * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ N = 0 :=
    two_pow_mul_inv_mod_zero (by omega) (by omega)
  have hz3 : (2 ^ l * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ N = 0 :=
    two_pow_mul_inv_mod_zero (by omega) (by omega)
  have hL : (n + 2 ^ l * ((2 ^ a * c_a') % 2 ^ P') + 2 ^ (l + d) * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ N = n := by
    rw [Nat.add_mod, hz2, add_zero, Nat.mod_mod, Nat.add_mod, hz1, add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt hn_lt]
  have hR : ((((2 ^ a * c_a') % 2 ^ P') - 1) + 2 ^ l * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ N =
      (((2 ^ a * c_a') % 2 ^ P') - 1) % 2 ^ N := by
    rw [Nat.add_mod, hz3, add_zero, Nat.mod_mod]
  rw [hL, hR] at hcong
  have h2P_ge2 : 2 ≤ 2 ^ P := by
    obtain ⟨ha1, _, _, _, _, _⟩ := riseStep_algebra hn_odd
    have : 2 ^ 1 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hca_eq : c_a % 2 ^ P = c_a' % 2 ^ P := by
    apply inv_odd_unique hca
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hPP'), hca']
    exact Nat.mod_eq_of_lt (by omega)
  have hua_eq : (2 ^ a * c_a') % 2 ^ P = (2 ^ a * c_a) % 2 ^ P := by
    rw [Nat.mul_mod (2 ^ a) c_a', ← hca_eq, ← Nat.mul_mod]
  have hdvdNP : 2 ^ N ∣ 2 ^ P := Nat.pow_dvd_pow 2 hNP
  have hdvdPP' : 2 ^ P ∣ 2 ^ P' := Nat.pow_dvd_pow 2 hPP'
  have hua_pos : 1 ≤ (2 ^ a * c_a) % 2 ^ P := ua_pos_of_inv haP hca
  have hsub_mod : (((2 ^ a * c_a') % 2 ^ P') - 1) % 2 ^ P = (((2 ^ a * c_a) % 2 ^ P) - 1) % 2 ^ P := by
    apply add_right_mod_cancel (z := 1) (Nat.one_le_pow P 2 (by decide))
    rw [Nat.sub_add_cancel hua'_pos, Nat.sub_add_cancel hua_pos,
      Nat.mod_mod_of_dvd _ hdvdPP', hua_eq, Nat.mod_mod]
  rw [hcong, ← Nat.mod_mod_of_dvd _ hdvdNP, hsub_mod, Nat.mod_mod_of_dvd _ hdvdNP]

/-- When `B + 1 ≤ s = a + b` and `a + l < N`, `u_s` vanishes modulo `2^(N + min 64 (t + l))`,
reducing to a 1-bit window borrow between `v_a` and `2^l * u_a`. -/
lemma r3_large_s {N B P n c_a : ℕ} (hNB : N ≤ B) (hn_odd : n % 2 = 1) (hn_lt : n < 2 ^ N)
    (_hgeB1 : B + 1 ≤ riseSum 3 n) (ha_lt : (riseStep n).1 < N) (hP : N + 64 ≤ P)
    (hs_big : B + 1 ≤ (riseStep n).1 + (riseStep (riseStep n).2).1)
    (hca : (3 ^ (riseStep n).1 * c_a) % 2 ^ P = 1) :
    let a := (riseStep n).1
    let l := fallExp n
    let wz := min 64 ((B + 1 - N) + l)
    let u_a := (2 ^ a * c_a) % 2 ^ P
    let v_a := u_a - 1
    n = (v_a % 2 ^ N + 2 ^ N - (2 ^ l * u_a) % 2 ^ N) % 2 ^ N ∧
      ((v_a / 2 ^ N) % 2 ^ wz + 2 ^ wz - ((2 ^ l * u_a) / 2 ^ N) % 2 ^ wz) % 2 ^ wz ≤ 1 := by
  set a := (riseStep n).1
  set l := fallExp n
  set b := (riseStep (riseStep n).2).1
  set d := fallExp (riseStep n).2
  set g := (riseStep (riseStep (riseStep n).2).2).1
  set s := a + b
  set wz := min 64 ((B + 1 - N) + l)
  set M := N + wz
  set P' := max P (s + 1)
  have hMP : M ≤ P := by omega
  have hPP' : P ≤ P' := le_max_left P (s + 1)
  have h1P' : 1 ≤ P' := by omega
  set c_a' := pureInvOdd (3 ^ a) P'
  set c_s' := pureInvOdd (3 ^ s) P'
  have hca' : (3 ^ a * c_a') % 2 ^ P' = 1 := (pureInvOdd_spec (three_pow_odd a) P' h1P').1
  have hcs' : (3 ^ s * c_s') % 2 ^ P' = 1 := (pureInvOdd_spec (three_pow_odd s) P' h1P').1
  have hua'_pos : 1 ≤ (2 ^ a * c_a') % 2 ^ P' := ua_pos_of_inv (by omega) hca'
  have hrs_eq : riseSum 3 n = a + b + g := by
    change a + (b + (g + 0)) = a + b + g; omega
  have hM_le_sl : M ≤ s + l := by omega
  have hcong := r3_extract_cong hn_odd (M := M) (P := P') (by omega) (by omega) hca' hcs' hua'_pos
  change (n + 2 ^ l * ((2 ^ a * c_a') % 2 ^ P') + 2 ^ (l + d) * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ M =
    (((2 ^ a * c_a') % 2 ^ P' - 1) + 2 ^ l * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ M at hcong
  have hz2 : (2 ^ (l + d) * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ M = 0 :=
    two_pow_mul_inv_mod_zero (by omega) (by omega)
  have hz3' : (2 ^ l * ((2 ^ s * c_s') % 2 ^ P')) % 2 ^ M = 0 :=
    two_pow_mul_inv_mod_zero (by omega) hM_le_sl
  rw [Nat.add_mod (n + 2 ^ l * ((2 ^ a * c_a') % 2 ^ P')), hz2, add_zero, Nat.mod_mod] at hcong
  rw [Nat.add_mod ((2 ^ a * c_a') % 2 ^ P' - 1), hz3', add_zero, Nat.mod_mod] at hcong
  set u_a := (2 ^ a * c_a) % 2 ^ P
  set v_a := u_a - 1
  have hua_pos : 1 ≤ u_a := ua_pos_of_inv (by omega) hca
  have h2P_ge2 : 2 ≤ 2 ^ P := by
    have : 2 ^ 1 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hca_eq : c_a % 2 ^ P = c_a' % 2 ^ P := by
    apply inv_odd_unique hca
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hPP'), hca']
    exact Nat.mod_eq_of_lt (by omega)
  have hua_eq : ((2 ^ a * c_a') % 2 ^ P') % 2 ^ P = u_a := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hPP')]
    dsimp only [u_a]
    rw [Nat.mul_mod (2 ^ a) c_a', ← hca_eq, ← Nat.mul_mod]
  have hdvdMP : 2 ^ M ∣ 2 ^ P := Nat.pow_dvd_pow 2 hMP
  have hua_M : ((2 ^ a * c_a') % 2 ^ P') % 2 ^ M = u_a % 2 ^ M := by
    rw [← Nat.mod_mod_of_dvd _ hdvdMP, hua_eq]
  have hva_M : (((2 ^ a * c_a') % 2 ^ P') - 1) % 2 ^ M = v_a % 2 ^ M := by
    have hva1 : v_a + 1 = u_a := by omega
    apply add_right_mod_cancel (z := 1) (Nat.one_le_pow M 2 (by decide))
    rw [Nat.sub_add_cancel hua'_pos, hva1, hua_M]
  have hcong2 : (n + 2 ^ l * u_a) % 2 ^ (N + wz) = v_a % 2 ^ (N + wz) := by
    change (n + 2 ^ l * u_a) % 2 ^ M = v_a % 2 ^ M
    rw [Nat.add_mod n, Nat.mul_mod (2 ^ l) u_a, ← hua_M, ← Nat.mul_mod, ← Nat.add_mod,
      hcong, hva_M]
  exact window_borrow_r2 hn_lt hcong2

/-- Two-sided 4-value window borrow & candidate recovery for `r = 3` meet-in-the-middle join. -/
lemma window_borrow_r3 {N start width l d n u_a v_a u_s : ℕ}
    (hn_lt : n < 2 ^ N) (hN_sl : N ≤ start + l)
    (hcong : (n + 2 ^ l * u_a + 2 ^ (l + d) * u_s) % 2 ^ (start + l + width) =
      (v_a + 2 ^ l * u_s) % 2 ^ (start + l + width)) :
    let W := 2 ^ width
    let vaN := v_a % 2 ^ N
    let uaN := u_a % 2 ^ N
    let usN := u_s % 2 ^ N
    let diffS := (usN + 2 ^ N - (2 ^ d * usN) % 2 ^ N) % 2 ^ N
    let keyL := ((v_a / 2 ^ (start + l)) % W + W - (u_a / 2 ^ start) % W) % W
    let keyR := (((2 ^ d * u_s) / 2 ^ start) % W + W - (u_s / 2 ^ start) % W) % W
    n = (vaN + 2 ^ l * (diffS + 2 ^ N - uaN)) % 2 ^ N ∧
      (keyL + 1 + W - keyR) % W ≤ 3 := by
  set W := 2 ^ width
  set S_sh := 2 ^ (start + l)
  have hW_pos : 1 ≤ W := Nat.one_le_pow width 2 (by decide)
  have hS_pos : 0 < S_sh := by positivity
  have h2N_pos : 1 ≤ 2 ^ N := Nat.one_le_pow N 2 (by decide)
  have hpowM : 2 ^ (start + l + width) = S_sh * W := Nat.pow_add 2 (start + l) width
  refine ⟨?_, ?_⟩
  · have hdvdN : 2 ^ N ∣ 2 ^ (start + l + width) := Nat.pow_dvd_pow 2 (by omega)
    have hmodN : (n + (2 ^ l * u_a + 2 ^ (l + d) * u_s)) % 2 ^ N = (v_a + 2 ^ l * u_s) % 2 ^ N := by
      rw [← add_assoc, ← Nat.mod_mod_of_dvd _ hdvdN, hcong, Nat.mod_mod_of_dvd _ hdvdN]
    set vaN := v_a % 2 ^ N
    set uaN := u_a % 2 ^ N
    set usN := u_s % 2 ^ N
    set usdN := (2 ^ d * usN) % 2 ^ N
    set diffS := (usN + 2 ^ N - usdN) % 2 ^ N
    set cand := (vaN + 2 ^ l * (diffS + 2 ^ N - uaN)) % 2 ^ N
    have hcand_lt : cand < 2 ^ N := Nat.mod_lt _ (by positivity)
    have huaN_lt : uaN < 2 ^ N := Nat.mod_lt _ (by positivity)
    have husdN_lt : usdN < 2 ^ N := Nat.mod_lt _ (by positivity)
    have hdiff_add : (diffS + usdN) % 2 ^ N = usN := by
      dsimp only [diffS]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega : usdN ≤ usN + 2 ^ N),
        Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity))]
    have hcand_cong : (cand + (2 ^ l * u_a + 2 ^ (l + d) * u_s)) % 2 ^ N =
        (v_a + 2 ^ l * u_s) % 2 ^ N := by
      have husd_eq : (2 ^ (l + d) * u_s) % 2 ^ N = (2 ^ l * usdN) % 2 ^ N := by
        have h1 : 2 ^ (l + d) * u_s = 2 ^ l * (2 ^ d * u_s) := by rw [pow_add]; ring
        have h2 : (2 ^ d * u_s) % 2 ^ N = usdN := by
          dsimp only [usdN, usN]; rw [Nat.mul_mod (2 ^ d) (u_s % 2 ^ N), Nat.mod_mod, ← Nat.mul_mod]
        rw [h1, Nat.mul_mod (2 ^ l) (2 ^ d * u_s), h2]
        rw [Nat.mul_mod (2 ^ l) usdN, Nat.mod_eq_of_lt husdN_lt]
      have hua_eq : (2 ^ l * u_a) % 2 ^ N = (2 ^ l * uaN) % 2 ^ N := by
        dsimp only [uaN]; rw [Nat.mul_mod (2 ^ l) (u_a % 2 ^ N), Nat.mod_mod, ← Nat.mul_mod]
      rw [Nat.add_mod cand, Nat.add_mod (2 ^ l * u_a), hua_eq, husd_eq,
        ← Nat.add_mod (2 ^ l * uaN) (2 ^ l * usdN), ← Nat.add_mod cand]
      dsimp only [cand]
      rw [Nat.mod_add_mod]
      have hcomb : vaN + 2 ^ l * (diffS + 2 ^ N - uaN) + (2 ^ l * uaN + 2 ^ l * usdN) =
          vaN + 2 ^ l * ((diffS + usdN) + 2 ^ N) := by
        have hsub1 : diffS + 2 ^ N - uaN + uaN = diffS + 2 ^ N :=
          Nat.sub_add_cancel (by omega)
        calc vaN + 2 ^ l * (diffS + 2 ^ N - uaN) + (2 ^ l * uaN + 2 ^ l * usdN)
            = vaN + 2 ^ l * ((diffS + 2 ^ N - uaN + uaN) + usdN) := by ring
          _ = vaN + 2 ^ l * ((diffS + 2 ^ N) + usdN) := by rw [hsub1]
          _ = vaN + 2 ^ l * ((diffS + usdN) + 2 ^ N) := by ring
      rw [hcomb, Nat.add_mod vaN, Nat.mul_mod (2 ^ l), Nat.add_mod_right, hdiff_add,
        ← Nat.mul_mod, ← Nat.add_mod]
      exact Nat.mod_add_mod v_a (2 ^ N) (2 ^ l * u_s)
    have heq_mod := add_right_mod_cancel h2N_pos (hmodN.trans hcand_cong.symm)
    rwa [Nat.mod_eq_of_lt hn_lt, Nat.mod_eq_of_lt hcand_lt] at heq_mod
  · rw [hpowM] at hcong
    have hdiv : ((n + 2 ^ l * u_a + 2 ^ (l + d) * u_s) / S_sh) % W =
        ((v_a + 2 ^ l * u_s) / S_sh) % W := by
      rw [div_mod_eq_mod_mul_div _ S_sh W hS_pos hW_pos,
        div_mod_eq_mod_mul_div _ S_sh W hS_pos hW_pos, hcong]
    set qA₁ := u_a / 2 ^ start
    set rA₁ := u_a % 2 ^ start
    set qA₂ := (2 ^ d * u_s) / 2 ^ start
    set rA₂ := (2 ^ d * u_s) % 2 ^ start
    set qB₁ := v_a / S_sh
    set rB₁ := v_a % S_sh
    set qB₂ := u_s / 2 ^ start
    set rB₂ := u_s % 2 ^ start
    have hS_split : 2 ^ l * 2 ^ start = S_sh := by dsimp only [S_sh]; rw [← pow_add, add_comm]
    have hL_split : n + 2 ^ l * u_a + 2 ^ (l + d) * u_s =
        (n + 2 ^ l * rA₁ + 2 ^ l * rA₂) + S_sh * (qA₁ + qA₂) := by
      have ha_dm := (Nat.div_add_mod u_a (2 ^ start)).symm
      have hd_dm := (Nat.div_add_mod (2 ^ d * u_s) (2 ^ start)).symm
      have hld : 2 ^ (l + d) * u_s = 2 ^ l * (2 ^ d * u_s) := by rw [pow_add]; ring
      calc n + 2 ^ l * u_a + 2 ^ (l + d) * u_s
          = n + 2 ^ l * (2 ^ start * qA₁ + rA₁) + 2 ^ l * (2 ^ start * qA₂ + rA₂) := by
            rw [hld]; conv_lhs => rw [ha_dm, hd_dm]
        _ = (n + 2 ^ l * rA₁ + 2 ^ l * rA₂) + (2 ^ l * 2 ^ start) * (qA₁ + qA₂) := by ring
        _ = (n + 2 ^ l * rA₁ + 2 ^ l * rA₂) + S_sh * (qA₁ + qA₂) := by rw [hS_split]
    have hR_split : v_a + 2 ^ l * u_s = (rB₁ + 2 ^ l * rB₂) + S_sh * (qB₁ + qB₂) := by
      have hv_dm := (Nat.div_add_mod v_a S_sh).symm
      have hs_dm := (Nat.div_add_mod u_s (2 ^ start)).symm
      calc v_a + 2 ^ l * u_s
          = (S_sh * qB₁ + rB₁) + 2 ^ l * (2 ^ start * qB₂ + rB₂) := by
            conv_lhs => rw [hv_dm, hs_dm]
        _ = (rB₁ + 2 ^ l * rB₂) + S_sh * qB₁ + (2 ^ l * 2 ^ start) * qB₂ := by ring
        _ = (rB₁ + 2 ^ l * rB₂) + S_sh * (qB₁ + qB₂) := by rw [hS_split]; ring
    rw [hL_split, Nat.add_mul_div_left _ _ hS_pos,
      hR_split, Nat.add_mul_div_left _ _ hS_pos] at hdiv
    set cL := (n + 2 ^ l * rA₁ + 2 ^ l * rA₂) / S_sh
    set cR := (rB₁ + 2 ^ l * rB₂) / S_sh
    have hcL_le : cL ≤ 2 := by
      have hn_S : n < S_sh := Nat.lt_of_lt_of_le hn_lt (Nat.pow_le_pow_right (by decide) hN_sl)
      have hr1 : 2 ^ l * rA₁ < S_sh := by
        rw [← hS_split]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by positivity)
      have hr2 : 2 ^ l * rA₂ < S_sh := by
        rw [← hS_split]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by positivity)
      have hlt3 : n + 2 ^ l * rA₁ + 2 ^ l * rA₂ < S_sh * 3 := by omega
      have := Nat.div_lt_of_lt_mul hlt3
      omega
    have hcR_le : cR ≤ 1 := by
      have hrB1 : rB₁ < S_sh := Nat.mod_lt _ hS_pos
      have hrB2 : 2 ^ l * rB₂ < S_sh := by
        rw [← hS_split]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by positivity)
      have hlt2 : rB₁ + 2 ^ l * rB₂ < S_sh * 2 := by omega
      have := Nat.div_lt_of_lt_mul hlt2
      omega
    set keyL := (qB₁ % W + W - qA₁ % W) % W
    set keyR := (qA₂ % W + W - qB₂ % W) % W
    set δ := cL + 1 - cR
    have hδ_le : δ ≤ 3 := Nat.le_trans (Nat.sub_le (cL + 1) cR) (Nat.add_le_add_right hcL_le 1)
    have hkeyL_add : (keyL + qA₁ % W) % W = qB₁ % W := by
      dsimp only [keyL]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by have := Nat.mod_lt qA₁ hW_pos; omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hW_pos)]
    have hkeyR_add : (keyR + qB₂ % W) % W = qA₂ % W := by
      dsimp only [keyR]
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by have := Nat.mod_lt qB₂ hW_pos; omega),
        Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hW_pos)]
    have heq_δ : (keyL + 1 + W - keyR) % W = δ % W := by
      apply add_right_mod_cancel (z := keyR + qA₁ % W + qB₂ % W + cR) hW_pos
      have hkr_lt : keyR < W := Nat.mod_lt _ hW_pos
      have hL_sum : keyL + 1 + W - keyR + (keyR + qA₁ % W + qB₂ % W + cR) =
          (keyL + qA₁ % W) + (cR + qB₂ % W + 1) + W :=
        (fun (kL kR a1 b2 cr : ℕ) (hkr : kR < W) =>
          (by omega : kL + 1 + W - kR + (kR + a1 + b2 + cr) = (kL + a1) + (cr + b2 + 1) + W))
          keyL keyR (qA₁ % W) (qB₂ % W) cR hkr_lt
      have hR_sum : δ + (keyR + qA₁ % W + qB₂ % W + cR) =
          (keyR + qB₂ % W) + ((cL + 1) + qA₁ % W) :=
        (fun (cl cr kR a1 b2 : ℕ) (hcr : cr ≤ 1) =>
          (by omega : (cl + 1 - cr) + (kR + a1 + b2 + cr) = (kR + b2) + ((cl + 1) + a1)))
          cL cR keyR (qA₁ % W) (qB₂ % W) hcR_le
      rw [hL_sum, Nat.add_mod_right, Nat.add_mod (keyL + qA₁ % W), hkeyL_add, Nat.add_mod_mod]
      rw [hR_sum, Nat.add_mod (keyR + qB₂ % W), hkeyR_add, Nat.add_mod_mod]
      have hL2 : (qB₁ % W + (cR + qB₂ % W + 1)) % W = ((cR + (qB₁ + qB₂)) + 1) % W := by
        have t1 : qB₁ % W + (cR + qB₂ % W + 1) = cR + (qB₁ % W + qB₂ % W) + 1 := by ring
        rw [t1, Nat.add_mod _ 1, Nat.add_mod cR, ← Nat.add_mod qB₁ qB₂,
          ← Nat.add_mod cR (qB₁ + qB₂), ← Nat.add_mod (cR + (qB₁ + qB₂)) 1]
      have hR2 : (qA₂ % W + (cL + 1 + qA₁ % W)) % W = ((cL + (qA₁ + qA₂)) + 1) % W := by
        have t1 : qA₂ % W + (cL + 1 + qA₁ % W) = cL + (qA₁ % W + qA₂ % W) + 1 := by ring
        rw [t1, Nat.add_mod _ 1, Nat.add_mod cL, ← Nat.add_mod qA₁ qA₂,
          ← Nat.add_mod cL (qA₁ + qA₂), ← Nat.add_mod (cL + (qA₁ + qA₂)) 1]
      rw [hL2, hR2, Nat.add_mod (cR + (qB₁ + qB₂)) 1, ← hdiv, ← Nat.add_mod (cL + (qA₁ + qA₂)) 1]
    rw [heq_δ]
    exact Nat.le_trans (Nat.mod_le δ W) hδ_le

/-- Target emitted left key in `[0, W + 2)` matching `(keyL, keyR)` across the `0 / W` boundary. -/
def targetKeyL (W keyL keyR : ℕ) : ℕ :=
  if keyL ≤ 1 ∧ keyL + 1 < keyR then keyL + W else keyL

/-- Target emitted right key in `[0, W]` matching `(keyL, keyR)` across the `0 / W` boundary. -/
def targetKeyR (W keyL keyR : ℕ) : ℕ :=
  if keyL + 1 = W ∧ keyR = 0 then W else keyR

lemma targetKeyL_lt_of_lt {W keyL keyR : ℕ} (hkL : keyL < W) :
    targetKeyL W keyL keyR < W + 2 := by
  unfold targetKeyL
  split_ifs <;> omega

lemma emit_keys_cover {W keyL keyR : ℕ} (hW : 4 ≤ W) (hkL : keyL < W) (hkR : keyR < W)
    (hborrow : (keyL + 1 + W - keyR) % W ≤ 3) :
    let tL := targetKeyL W keyL keyR
    let tR := targetKeyR W keyL keyR
    (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧
      (tR = keyR ∨ (keyR = 0 ∧ tR = W)) ∧
      tR ≤ tL + 1 ∧ tL ≤ tR + 2 := by
  dsimp only [targetKeyL, targetKeyR]
  by_cases hlt : keyL + 1 < keyR
  · have hmod_lt : keyL + 1 + W - keyR < W := by omega
    rw [Nat.mod_eq_of_lt hmod_lt] at hborrow
    have hkL1 : keyL ≤ 1 := by omega
    have hcondL : keyL ≤ 1 ∧ keyL + 1 < keyR := ⟨hkL1, hlt⟩
    have hcondR : ¬ (keyL + 1 = W ∧ keyR = 0) := by omega
    rw [if_pos hcondL, if_neg hcondR]
    exact ⟨Or.inr ⟨hkL1, rfl⟩, Or.inl rfl, by omega, by omega⟩
  · by_cases htop : keyL + 1 = W ∧ keyR = 0
    · have hcondL : ¬ (keyL ≤ 1 ∧ keyL + 1 < keyR) := by omega
      rw [if_neg hcondL, if_pos htop]
      exact ⟨Or.inl rfl, Or.inr ⟨htop.2, rfl⟩, by omega, by omega⟩
    · have hcondL : ¬ (keyL ≤ 1 ∧ keyL + 1 < keyR) := fun h => hlt h.2
      rw [if_neg hcondL, if_neg htop]
      have hgeW : W ≤ keyL + 1 + W - keyR := by omega
      have hlt2W : keyL + 1 + W - keyR < W + W := by omega
      have hmod_eq : (keyL + 1 + W - keyR) % W = keyL + 1 - keyR := by
        conv_lhs => rw [show keyL + 1 + W - keyR = (keyL + 1 - keyR) + W * 1 by omega]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_eq] at hborrow
      exact ⟨Or.inl rfl, Or.inl rfl, by omega, by omega⟩

/-- Fall-exponent bucket membership predicate `[lo, cap]` (or `[lo, ∞)` when `many = true`). -/
def InBucketRange (lo cap : ℕ) (many : Bool) (x : ℕ) : Prop :=
  lo ≤ x ∧ (many = true ∨ x ≤ cap)

/-- Canonical mathematical left target key `< 2^(L_lo + D_lo + (B + 1 - N)) + 2` for `n`. -/
def canonTargetKeyL (N B L_lo D_lo n : ℕ) : ℕ :=
  let a := (riseStep n).1
  let l := fallExp n
  let b := (riseStep (riseStep n).2).1
  let d := fallExp (riseStep n).2
  let s := a + b
  let P := 2 * N + 128
  let start := N - L_lo
  let W := 2 ^ (L_lo + D_lo + (B + 1 - N))
  let ua := (2 ^ a * pureInvOdd (3 ^ a) P) % 2 ^ P
  let va := ua - 1
  let us := (2 ^ s * pureInvOdd (3 ^ s) P) % 2 ^ P
  let keyL := ((va / 2 ^ (start + l)) % W + W - (ua / 2 ^ start) % W) % W
  let keyR := (((2 ^ d * us) / 2 ^ start) % W + W - (us / 2 ^ start) % W) % W
  targetKeyL W keyL keyR

lemma canonTargetKeyL_lt (N B L_lo D_lo n : ℕ) :
    canonTargetKeyL N B L_lo D_lo n < 2 ^ (L_lo + D_lo + (B + 1 - N)) + 2 := by
  dsimp only [canonTargetKeyL]
  exact targetKeyL_lt_of_lt (Nat.mod_lt _ (by positivity))

/-- Bucket-and-key-slice validity predicate for parallelized in-kernel `r = 3` verification. -/
def ValidBucketSlice3 (N B L_lo L_cap : ℕ) (L_many : Bool)
    (D_lo D_cap : ℕ) (D_many : Bool) (p_lo p_hi : ℕ) : Prop :=
  ∀ n : ℕ, n % 2 = 1 → n < 2 ^ N →
    InBucketRange L_lo L_cap L_many (fallExp n) →
    InBucketRange D_lo D_cap D_many (fallExp (riseStep n).2) →
    p_lo ≤ canonTargetKeyL N B L_lo D_lo n →
    canonTargetKeyL N B L_lo D_lo n < p_hi →
    riseSum 3 n ≤ B

theorem validBucketSlice3_join {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {p_lo p_mid p_hi : ℕ}
    (h1 : ValidBucketSlice3 N B L_lo L_cap L_many D_lo D_cap D_many p_lo p_mid)
    (h2 : ValidBucketSlice3 N B L_lo L_cap L_many D_lo D_cap D_many p_mid p_hi) :
    ValidBucketSlice3 N B L_lo L_cap L_many D_lo D_cap D_many p_lo p_hi := by
  intro n ho hN hL hD hlo hhi
  by_cases hm : canonTargetKeyL N B L_lo D_lo n < p_mid
  · exact h1 n ho hN hL hD hlo hm
  · exact h2 n ho hN hL hD (Nat.le_of_not_lt hm) hhi

theorem validBuckets3_to_valid {N B H : ℕ} (hH : 2 ≤ H)
    (h00 : ValidBucketSlice3 N B 1 (H - 1) false 1 (H - 1) false 0
      (2 ^ (1 + 1 + (B + 1 - N)) + 2))
    (h01 : ValidBucketSlice3 N B 1 (H - 1) false H H true 0
      (2 ^ (1 + H + (B + 1 - N)) + 2))
    (h10 : ValidBucketSlice3 N B H H true 1 (H - 1) false 0
      (2 ^ (H + 1 + (B + 1 - N)) + 2))
    (h11 : ValidBucketSlice3 N B H H true H H true 0
      (2 ^ (H + H + (B + 1 - N)) + 2)) :
    RiseCap.Valid 3 N B := by
  intro n ho hN
  obtain ⟨_, hl1, _, hn1_odd, _, _⟩ := riseStep_algebra ho
  obtain ⟨_, hd1, _, _, _, _⟩ := riseStep_algebra hn1_odd
  by_cases hL : fallExp n ≤ H - 1
  · by_cases hD : fallExp (riseStep n).2 ≤ H - 1
    · exact h00 n ho hN ⟨hl1, Or.inr hL⟩ ⟨hd1, Or.inr hD⟩ (Nat.zero_le _)
        (canonTargetKeyL_lt N B 1 1 n)
    · exact h01 n ho hN ⟨hl1, Or.inr hL⟩ ⟨by omega, Or.inl rfl⟩ (Nat.zero_le _)
        (canonTargetKeyL_lt N B 1 H n)
  · by_cases hD : fallExp (riseStep n).2 ≤ H - 1
    · exact h10 n ho hN ⟨by omega, Or.inl rfl⟩ ⟨hd1, Or.inr hD⟩ (Nat.zero_le _)
        (canonTargetKeyL_lt N B H 1 n)
    · exact h11 n ho hN ⟨by omega, Or.inl rfl⟩ ⟨by omega, Or.inl rfl⟩ (Nat.zero_le _)
        (canonTargetKeyL_lt N B H H n)

/-- Polymorphic strict `Nat` binder forcing `x` to a GMP literal in Lean's kernel. -/
def bindStrict {α : Type} (d : α) (x : ℕ) (f : ℕ → α) : α :=
  match Nat.add 1 x with
  | 0 => d
  | y + 1 => f y

@[simp] private lemma bindStrict_eq {α : Type} (d : α) (x : ℕ) (f : ℕ → α) :
    bindStrict d x f = f x := by
  unfold bindStrict
  have h : Nat.add 1 x = x + 1 := Nat.add_comm 1 x
  rw [h]

structure RowA where
  a : ℕ
  va : ℕ
  ua : ℕ
  vaN : ℕ
  uaN : ℕ

def mkRowA (a va ua vaN uaN : ℕ) : RowA :=
  match Nat.add 1 a, Nat.add 1 va, Nat.add 1 ua, Nat.add 1 vaN, Nat.add 1 uaN with
  | av + 1, vav + 1, uav + 1, vaNv + 1, uaNv + 1 => ⟨av, vav, uav, vaNv, uaNv⟩
  | _, _, _, _, _ => ⟨0, 0, 0, 0, 0⟩

@[simp] private lemma mkRowA_eq (a va ua vaN uaN : ℕ) :
    mkRowA a va ua vaN uaN = ⟨a, va, ua, vaN, uaN⟩ := by
  unfold mkRowA
  rw [show Nat.add 1 a = a + 1 from Nat.add_comm 1 a,
    show Nat.add 1 va = va + 1 from Nat.add_comm 1 va,
    show Nat.add 1 ua = ua + 1 from Nat.add_comm 1 ua,
    show Nat.add 1 vaN = vaN + 1 from Nat.add_comm 1 vaN,
    show Nat.add 1 uaN = uaN + 1 from Nat.add_comm 1 uaN]

structure RowS where
  s : ℕ
  us : ℕ
  usN : ℕ

def mkRowS (s us usN : ℕ) : RowS :=
  match Nat.add 1 s, Nat.add 1 us, Nat.add 1 usN with
  | sv + 1, usv + 1, usNv + 1 => ⟨sv, usv, usNv⟩
  | _, _, _ => ⟨0, 0, 0⟩

@[simp] private lemma mkRowS_eq (s us usN : ℕ) :
    mkRowS s us usN = ⟨s, us, usN⟩ := by
  unfold mkRowS
  rw [show Nat.add 1 s = s + 1 from Nat.add_comm 1 s,
    show Nat.add 1 us = us + 1 from Nat.add_comm 1 us,
    show Nat.add 1 usN = usN + 1 from Nat.add_comm 1 usN]

structure EntryL where
  key : ℕ
  a : ℕ
  l : ℕ
  vaN : ℕ
  uaN : ℕ

def mkEntryL (k a l vaN uaN : ℕ) : EntryL :=
  match Nat.add 1 k, Nat.add 1 a, Nat.add 1 l, Nat.add 1 vaN, Nat.add 1 uaN with
  | kv + 1, av + 1, lv + 1, vaNv + 1, uaNv + 1 => ⟨kv, av, lv, vaNv, uaNv⟩
  | _, _, _, _, _ => ⟨0, 0, 0, 0, 0⟩

@[simp] private lemma mkEntryL_eq (k a l vaN uaN : ℕ) :
    mkEntryL k a l vaN uaN = ⟨k, a, l, vaN, uaN⟩ := by
  unfold mkEntryL
  rw [show Nat.add 1 k = k + 1 from Nat.add_comm 1 k,
    show Nat.add 1 a = a + 1 from Nat.add_comm 1 a,
    show Nat.add 1 l = l + 1 from Nat.add_comm 1 l,
    show Nat.add 1 vaN = vaN + 1 from Nat.add_comm 1 vaN,
    show Nat.add 1 uaN = uaN + 1 from Nat.add_comm 1 uaN]

structure EntryR where
  key : ℕ
  s : ℕ
  diffS : ℕ

def mkEntryR (k s diffS : ℕ) : EntryR :=
  match Nat.add 1 k, Nat.add 1 s, Nat.add 1 diffS with
  | kv + 1, sv + 1, dv + 1 => ⟨kv, sv, dv⟩
  | _, _, _ => ⟨0, 0, 0⟩

@[simp] private lemma mkEntryR_eq (k s diffS : ℕ) :
    mkEntryR k s diffS = ⟨k, s, diffS⟩ := by
  unfold mkEntryR
  rw [show Nat.add 1 k = k + 1 from Nat.add_comm 1 k,
    show Nat.add 1 s = s + 1 from Nat.add_comm 1 s,
    show Nat.add 1 diffS = diffS + 1 from Nat.add_comm 1 diffS]

/-- 16-way bucket bundle for structural in-kernel 4-bit radix sorting. -/
structure B16 (α : Type) where
  b0 : List α
  b1 : List α
  b2 : List α
  b3 : List α
  b4 : List α
  b5 : List α
  b6 : List α
  b7 : List α
  b8 : List α
  b9 : List α
  b10 : List α
  b11 : List α
  b12 : List α
  b13 : List α
  b14 : List α
  b15 : List α

def emptyB16 (α : Type) : B16 α :=
  ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def revOnto {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => revOnto xs (x :: acc)
  termination_by structural xs => xs

def pushB16 {α : Type} (d : ℕ) (x : α) : B16 α → B16 α
  | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =>
    if Nat.blt d 8 then
      if Nat.blt d 4 then
        if Nat.blt d 2 then
          if Nat.beq d 0 then ⟨x :: b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, x :: b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
        else
          if Nat.beq d 2 then ⟨b0, b1, x :: b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, x :: b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
      else
        if Nat.blt d 6 then
          if Nat.beq d 4 then ⟨b0, b1, b2, b3, x :: b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, x :: b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
        else
          if Nat.beq d 6 then ⟨b0, b1, b2, b3, b4, b5, x :: b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, x :: b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    else
      if Nat.blt d 12 then
        if Nat.blt d 10 then
          if Nat.beq d 8 then ⟨b0, b1, b2, b3, b4, b5, b6, b7, x :: b8, b9, b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, x :: b9, b10, b11, b12, b13, b14, b15⟩
        else
          if Nat.beq d 10 then ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, x :: b10, b11, b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, x :: b11, b12, b13, b14, b15⟩
      else
        if Nat.blt d 14 then
          if Nat.beq d 12 then ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, x :: b12, b13, b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, x :: b13, b14, b15⟩
        else
          if Nat.beq d 14 then ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, x :: b14, b15⟩
          else ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, x :: b15⟩

def scatterB16 {α : Type} (getKey : α → ℕ) (sh : ℕ) : List α → B16 α → B16 α
  | [], b => b
  | x :: xs, b =>
    match pushB16 (Nat.land (Nat.shiftRight (getKey x) sh) 15) x b with
    | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =>
      scatterB16 getKey sh xs ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  termination_by structural xs => xs

def gatherB16 {α : Type} : B16 α → List α
  | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ =>
    revOnto b0 (revOnto b1 (revOnto b2 (revOnto b3
    (revOnto b4 (revOnto b5 (revOnto b6 (revOnto b7
    (revOnto b8 (revOnto b9 (revOnto b10 (revOnto b11
    (revOnto b12 (revOnto b13 (revOnto b14 (revOnto b15 [])))))))))))))))

def radixPasses {α : Type} (getKey : α → ℕ) : ℕ → ℕ → List α → List α
  | 0, _, xs => xs
  | p + 1, sh, xs =>
    bindStrict xs (Nat.add sh 4) fun sh' =>
      radixPasses getKey p sh' (gatherB16 (scatterB16 getKey sh xs (emptyB16 α)))
  termination_by structural p => p

private def inB16 {α : Type} (z : α) (b : B16 α) : Prop :=
  z ∈ b.b0 ∨ z ∈ b.b1 ∨ z ∈ b.b2 ∨ z ∈ b.b3 ∨
  z ∈ b.b4 ∨ z ∈ b.b5 ∨ z ∈ b.b6 ∨ z ∈ b.b7 ∨
  z ∈ b.b8 ∨ z ∈ b.b9 ∨ z ∈ b.b10 ∨ z ∈ b.b11 ∨
  z ∈ b.b12 ∨ z ∈ b.b13 ∨ z ∈ b.b14 ∨ z ∈ b.b15

private lemma mem_revOnto_right {α : Type} {z : α} : ∀ {xs acc : List α}, z ∈ acc → z ∈ revOnto xs acc
  | [], _, h => h
  | x :: xs, acc, h => @mem_revOnto_right α z xs (x :: acc) (List.mem_cons_of_mem x h)

private lemma mem_revOnto_left {α : Type} {z : α} : ∀ {xs acc : List α}, z ∈ xs → z ∈ revOnto xs acc
  | [], _, h => by cases h
  | _ :: _, _, h => by
    dsimp only [revOnto]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact mem_revOnto_right List.mem_cons_self
    · exact mem_revOnto_left hxs

private lemma inB16_pushB16_self {α : Type} (d : ℕ) (x : α) (b : B16 α) :
    inB16 x (pushB16 d x b) := by
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  unfold pushB16
  split_ifs <;> simp [inB16]

private lemma inB16_pushB16_of_in {α : Type} (d : ℕ) (x z : α) (b : B16 α) (h : inB16 z b) :
    inB16 z (pushB16 d x b) := by
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  unfold inB16 at h
  unfold pushB16
  split_ifs <;> simp only [inB16, List.mem_cons] <;>
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h]

private lemma inB16_scatterB16 {α : Type} (getKey : α → ℕ) (sh : ℕ) {z : α}
    (xs : List α) : ∀ (b : B16 α), (z ∈ xs ∨ inB16 z b) → inB16 z (scatterB16 getKey sh xs b) := by
  induction xs with
  | nil =>
    intro b h
    rcases h with h | hb
    · cases h
    · exact hb
  | cons x xs ih =>
    intro b h
    dsimp only [scatterB16]
    have hpush : z ∈ xs ∨ inB16 z (pushB16 (Nat.land (Nat.shiftRight (getKey x) sh) 15) x b) := by
      rcases h with hcons | hb
      · rcases List.mem_cons.mp hcons with rfl | hxs
        · exact Or.inr (inB16_pushB16_self _ z b)
        · exact Or.inl hxs
      · exact Or.inr (inB16_pushB16_of_in _ x z b hb)
    rcases hpb : pushB16 (Nat.land (Nat.shiftRight (getKey x) sh) 15) x b with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
    rw [hpb] at hpush
    exact ih _ hpush

private lemma mem_gatherB16 {α : Type} {z : α} (b : B16 α) (h : inB16 z b) :
    z ∈ gatherB16 b := by
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  unfold inB16 at h
  dsimp only [gatherB16]
  have mr := @mem_revOnto_right α z
  have ml := @mem_revOnto_left α z
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact ml h
  · exact mr (ml h)
  · exact mr (mr (ml h))
  · exact mr (mr (mr (ml h)))
  · exact mr (mr (mr (mr (ml h))))
  · exact mr (mr (mr (mr (mr (ml h)))))
  · exact mr (mr (mr (mr (mr (mr (ml h))))))
  · exact mr (mr (mr (mr (mr (mr (mr (ml h)))))))
  · exact mr (mr (mr (mr (mr (mr (mr (mr (ml h))))))))
  · exact mr (mr (mr (mr (mr (mr (mr (mr (mr (ml h)))))))))
  · exact mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (ml h))))))))))
  · exact mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (ml h)))))))))))
  · exact mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (ml h))))))))))))
  · exact mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (ml h)))))))))))))
  · exact mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (ml h))))))))))))))
  · exact mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (mr (ml h)))))))))))))))

lemma mem_radixPasses {α : Type} (getKey : α → ℕ) :
    ∀ (p sh : ℕ) (xs : List α) {z : α}, z ∈ xs → z ∈ radixPasses getKey p sh xs
  | 0, _, _, _, h => h
  | p + 1, sh, xs, _, h => by
    dsimp only [radixPasses]
    rw [bindStrict_eq]
    exact mem_radixPasses getKey p (Nat.add sh 4) _
      (mem_gatherB16 _ (inB16_scatterB16 getKey sh xs (emptyB16 α) (Or.inl h)))

def isSortedL : List EntryL → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble a.key b.key && isSortedL (b :: rest)

def isSortedR : List EntryR → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.ble a.key b.key && isSortedR (b :: rest)

private lemma isSortedL_tail {x : EntryL} {xs : List EntryL} (h : isSortedL (x :: xs) = true) :
    isSortedL xs = true := by
  cases xs with
  | nil => rfl
  | cons y rest => exact (Bool.and_eq_true_iff.mp h).2

private lemma isSortedL_head_le {x : EntryL} :
    ∀ {xs : List EntryL}, isSortedL (x :: xs) = true → ∀ e ∈ xs, x.key ≤ e.key
  | [], _, _, he => by cases he
  | y :: rest, h, e, he => by
    obtain ⟨hxy, htail⟩ := Bool.and_eq_true_iff.mp h
    have hxy' : x.key ≤ y.key := Nat.le_of_ble_eq_true hxy
    rcases List.mem_cons.mp he with rfl | hrest
    · exact hxy'
    · exact Nat.le_trans hxy' (isSortedL_head_le htail e hrest)

private lemma isSortedR_tail {x : EntryR} {xs : List EntryR} (h : isSortedR (x :: xs) = true) :
    isSortedR xs = true := by
  cases xs with
  | nil => rfl
  | cons y rest => exact (Bool.and_eq_true_iff.mp h).2

private lemma isSortedR_head_le {x : EntryR} :
    ∀ {xs : List EntryR}, isSortedR (x :: xs) = true → ∀ e ∈ xs, x.key ≤ e.key
  | [], _, _, he => by cases he
  | y :: rest, h, e, he => by
    obtain ⟨hxy, htail⟩ := Bool.and_eq_true_iff.mp h
    have hxy' : x.key ≤ y.key := Nat.le_of_ble_eq_true hxy
    rcases List.mem_cons.mp he with rfl | hrest
    · exact hxy'
    · exact Nat.le_trans hxy' (isSortedR_head_le htail e hrest)

def dropSmallR (kL : ℕ) : List EntryR → List EntryR
  | [] => []
  | eR :: ys' => if Nat.blt (Nat.add eR.key 2) kL then dropSmallR kL ys' else eR :: ys'

private lemma dropSmallR_sorted (kL : ℕ) :
    ∀ {ys : List EntryR}, isSortedR ys = true → isSortedR (dropSmallR kL ys) = true
  | [], _ => rfl
  | eR :: ys', h => by
    dsimp only [dropSmallR]
    cases Nat.blt (Nat.add eR.key 2) kL
    · rw [ite_cond_false]; exact h
    · rw [ite_cond_true]; exact dropSmallR_sorted kL (isSortedR_tail h)

private lemma mem_dropSmallR (kL : ℕ) {eR : EntryR} (hge : kL ≤ eR.key + 2) :
    ∀ {ys : List EntryR}, eR ∈ ys → eR ∈ dropSmallR kL ys
  | [], h => h
  | y :: ys', h => by
    dsimp only [dropSmallR]
    cases hblt : Nat.blt (Nat.add y.key 2) kL
    · rw [ite_cond_false]; exact h
    · rw [ite_cond_true]
      have hlt : y.key + 2 < kL := by
        have := Nat.le_of_ble_eq_true hblt; rw [nat_add_eq] at this; omega
      rcases List.mem_cons.mp h with rfl | htail
      · omega
      · exact mem_dropSmallR kL hge htail

def scanRowR (ctzFuel B maskN twoN : ℕ) (eL : EntryL) : List EntryR → Bool
  | [] => true
  | eR :: rest =>
    if Nat.blt (Nat.add eL.key 1) eR.key then true
    else
      (if Nat.blt eL.a eR.s then
         bindB (Nat.land (Nat.add eL.vaN
           (Nat.shiftLeft (Nat.sub (Nat.add eR.diffS twoN) eL.uaN) eL.l)) maskN) fun cand =>
           fastReplay ctzFuel 3 B cand
       else true) &&
      scanRowR ctzFuel B maskN twoN eL rest

private lemma scanRowR_sound {ctzFuel B maskN twoN : ℕ} {eL : EntryL} {eR : EntryR}
    (hle : eR.key ≤ eL.key + 1) (has : eL.a < eR.s) :
    ∀ {ys : List EntryR}, isSortedR ys = true →
      scanRowR ctzFuel B maskN twoN eL ys = true → eR ∈ ys →
      fastReplay ctzFuel 3 B
        (Nat.land (Nat.add eL.vaN
          (Nat.shiftLeft (Nat.sub (Nat.add eR.diffS twoN) eL.uaN) eL.l)) maskN) = true
  | [], _, _, hmem => by cases hmem
  | y :: rest, hsort, hscan, hmem => by
    dsimp only [scanRowR] at hscan
    have hy_le : y.key ≤ eR.key := by
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact le_rfl
      · exact isSortedR_head_le hsort eR hrest
    have hnot_gt : Nat.blt (Nat.add eL.key 1) y.key = false := by
      rw [Bool.eq_false_iff]
      intro hh
      have := Nat.le_of_ble_eq_true hh
      rw [nat_add_eq] at this
      omega
    rw [hnot_gt, ite_cond_false] at hscan
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hscan
    rcases List.mem_cons.mp hmem with rfl | hrest
    · have has_t : Nat.blt eL.a eR.s = true := Nat.ble_eq_true_of_le has
      rw [has_t, ite_cond_true, bindB_eq] at hhead
      exact hhead
    · exact scanRowR_sound hle has (isSortedR_tail hsort) htail hrest

def twoPtrScan (ctzFuel B maskN twoN : ℕ) : List EntryL → List EntryR → Bool
  | [], _ => true
  | eL :: xs, ys =>
    let ys1 := dropSmallR eL.key ys
    scanRowR ctzFuel B maskN twoN eL ys1 && twoPtrScan ctzFuel B maskN twoN xs ys1

lemma twoPtrScan_sound {ctzFuel B maskN twoN : ℕ} {eL : EntryL} {eR : EntryR}
    (hle1 : eR.key ≤ eL.key + 1) (hle2 : eL.key ≤ eR.key + 2) (has : eL.a < eR.s) :
    ∀ {xs : List EntryL} {ys : List EntryR},
      isSortedL xs = true → isSortedR ys = true →
      twoPtrScan ctzFuel B maskN twoN xs ys = true →
      eL ∈ xs → eR ∈ ys →
      fastReplay ctzFuel 3 B
        (Nat.land (Nat.add eL.vaN
          (Nat.shiftLeft (Nat.sub (Nat.add eR.diffS twoN) eL.uaN) eL.l)) maskN) = true
  | [], _, _, _, _, hmemL, _ => by cases hmemL
  | x :: xs', ys, hsortL, hsortR, hscan, hmemL, hmemR => by
    dsimp only [twoPtrScan] at hscan
    obtain ⟨hrow, hrec⟩ := Bool.and_eq_true_iff.mp hscan
    have hsortR1 : isSortedR (dropSmallR x.key ys) = true := dropSmallR_sorted x.key hsortR
    rcases List.mem_cons.mp hmemL with rfl | htailL
    · exact scanRowR_sound hle1 has hsortR1 hrow (mem_dropSmallR eL.key hle2 hmemR)
    · have hx_le : x.key ≤ eL.key := isSortedL_head_le hsortL eL htailL
      have hmemR1 : eR ∈ dropSmallR x.key ys := mem_dropSmallR x.key (by omega) hmemR
      exact twoPtrScan_sound hle1 hle2 has (isSortedL_tail hsortL) hsortR1 hrec htailL hmemR1

def pushLIfInSlice (W p_lo p_hi kL a l vaN uaN : ℕ) (acc : List EntryL) : List EntryL :=
  let acc1 :=
    if Nat.ble p_lo kL && Nat.blt kL p_hi then mkEntryL kL a l vaN uaN :: acc else acc
  if Nat.ble kL 1 then
    bindStrict acc1 (Nat.add kL W) fun kL2 =>
      if Nat.ble p_lo kL2 && Nat.blt kL2 p_hi then mkEntryL kL2 a l vaN uaN :: acc1 else acc1
  else acc1

def genLInner (W maskW p_lo p_hi a ua_s vaN uaN : ℕ) :
    ℕ → ℕ → ℕ → List EntryL → List EntryL
  | 0, _, _, acc => acc
  | cnt + 1, l, va_cur, acc =>
    bindStrict acc (Nat.land (Nat.sub (Nat.add (Nat.land va_cur maskW) W) ua_s) maskW) fun kL =>
    bindStrict acc (Nat.shiftRight va_cur 1) fun va_next =>
    bindStrict acc (Nat.add l 1) fun l_next =>
      genLInner W maskW p_lo p_hi a ua_s vaN uaN cnt l_next va_next
        (pushLIfInSlice W p_lo p_hi kL a l vaN uaN acc)

def genLOuter (N start W maskW L_lo L_cap : ℕ) (L_many : Bool) (p_lo p_hi : ℕ) :
    List RowA → List EntryL → List EntryL
  | [], acc => acc
  | row :: rest, acc =>
    let max_l := Nat.sub (Nat.sub N 1) row.a
    let l_hi := if L_many then max_l else if Nat.ble L_cap max_l then L_cap else max_l
    if Nat.blt l_hi L_lo then
      genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rest acc
    else
      bindStrict acc (Nat.land (Nat.shiftRight row.ua start) maskW) fun ua_s =>
      bindStrict acc (Nat.shiftRight row.va (Nat.add start L_lo)) fun va_init =>
      bindStrict acc (Nat.sub (Nat.add l_hi 1) L_lo) fun cnt =>
        genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rest
          (genLInner W maskW p_lo p_hi row.a ua_s row.vaN row.uaN cnt L_lo va_init acc)

def pushRIfInSlice (twoN maskN W p_lo p_hi kR s d usN : ℕ) (acc : List EntryR) : List EntryR :=
  let in1 := Nat.ble p_lo (Nat.add kR 2) && Nat.ble kR p_hi
  let in2 := Nat.beq kR 0 && (Nat.ble p_lo (Nat.add W 2) && Nat.ble W p_hi)
  if in1 || in2 then
    bindStrict acc
      (Nat.land (Nat.sub (Nat.add usN twoN) (Nat.land (Nat.shiftLeft usN d) maskN)) maskN)
      fun diffS =>
        let acc1 := if in1 then mkEntryR kR s diffS :: acc else acc
        if in2 then mkEntryR W s diffS :: acc1 else acc1
  else acc

def genRInner (twoN maskN start W maskW maskSW p_lo p_hi s us_s usN : ℕ) :
    ℕ → ℕ → ℕ → List EntryR → List EntryR
  | 0, _, _, acc => acc
  | cnt + 1, d, us_cur, acc =>
    bindStrict acc (Nat.land (Nat.sub (Nat.add (Nat.shiftRight us_cur start) W) us_s) maskW) fun kR =>
    bindStrict acc (Nat.land (Nat.shiftLeft us_cur 1) maskSW) fun us_next =>
    bindStrict acc (Nat.add d 1) fun d_next =>
      genRInner twoN maskN start W maskW maskSW p_lo p_hi s us_s usN cnt d_next us_next
        (pushRIfInSlice twoN maskN W p_lo p_hi kR s d usN acc)

def genROuter (N t twoN maskN start W maskW maskSW D_lo D_cap : ℕ) (D_many : Bool)
    (p_lo p_hi : ℕ) : List RowS → List EntryR → List EntryR
  | [], acc => acc
  | row :: rest, acc =>
    let d_hi :=
      if D_many then
        let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) row.s
        if Nat.ble D_lo bound then bound else D_lo
      else D_cap
    if Nat.blt d_hi D_lo then
      genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rest acc
    else
      bindStrict acc (Nat.land (Nat.shiftRight row.us start) maskW) fun us_s =>
      bindStrict acc (Nat.land (Nat.shiftLeft row.us D_lo) maskSW) fun us_init =>
      bindStrict acc (Nat.sub (Nat.add d_hi 1) D_lo) fun cnt =>
        genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rest
          (genRInner twoN maskN start W maskW maskSW p_lo p_hi row.s us_s row.usN cnt D_lo us_init acc)

private lemma pushLIfInSlice_mono (W p_lo p_hi kL a l vaN uaN : ℕ) (acc : List EntryL)
    {e : EntryL} (h : e ∈ acc) : e ∈ pushLIfInSlice W p_lo p_hi kL a l vaN uaN acc := by
  dsimp only [pushLIfInSlice]
  rw [bindStrict_eq]
  split_ifs <;> simp [h]

private lemma pushLIfInSlice_self {W p_lo p_hi kL a l vaN uaN tL : ℕ} (acc : List EntryL)
    (htL : tL = kL ∨ (kL ≤ 1 ∧ tL = kL + W)) (hlo : p_lo ≤ tL) (hhi : tL < p_hi) :
    ⟨tL, a, l, vaN, uaN⟩ ∈ pushLIfInSlice W p_lo p_hi kL a l vaN uaN acc := by
  dsimp only [pushLIfInSlice]
  rw [bindStrict_eq, nat_add_eq]
  rcases htL with rfl | ⟨hk1, htLW⟩
  · have hin : (Nat.ble p_lo tL && Nat.blt tL p_hi) = true := by
      rw [Bool.and_eq_true_iff]
      exact ⟨Nat.ble_eq_true_of_le hlo, Nat.ble_eq_true_of_le hhi⟩
    rw [hin, ite_cond_true]
    split_ifs <;> simp
  · subst tL
    have hk1_b : Nat.ble kL 1 = true := Nat.ble_eq_true_of_le hk1
    have hin2 : (Nat.ble p_lo (kL + W) && Nat.blt (kL + W) p_hi) = true := by
      rw [Bool.and_eq_true_iff]
      exact ⟨Nat.ble_eq_true_of_le hlo, Nat.ble_eq_true_of_le hhi⟩
    rw [hk1_b, ite_cond_true, hin2, ite_cond_true, mkEntryL_eq]
    exact List.mem_cons_self

private lemma genLInner_mono (W maskW p_lo p_hi a ua_s vaN uaN : ℕ) :
    ∀ (cnt l va_cur : ℕ) (acc : List EntryL) {e : EntryL},
      e ∈ acc → e ∈ genLInner W maskW p_lo p_hi a ua_s vaN uaN cnt l va_cur acc
  | 0, _, _, _, _, h => h
  | cnt + 1, l, va_cur, acc, _, h => by
    dsimp only [genLInner]
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq]
    exact genLInner_mono W maskW p_lo p_hi a ua_s vaN uaN cnt _ _ _
      (pushLIfInSlice_mono _ _ _ _ _ _ _ _ acc h)

private lemma genLInner_mem {width p_lo p_hi a start va ua_s vaN uaN tL : ℕ}
    {W maskW : ℕ} (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1) :
    ∀ (cnt l_cur va_cur : ℕ) (acc : List EntryL) {l : ℕ},
      l_cur ≤ l → l < l_cur + cnt →
      va_cur = va / 2 ^ (start + l_cur) →
      (let keyL := ((va / 2 ^ (start + l)) % W + W - ua_s) % W
       (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧ p_lo ≤ tL ∧ tL < p_hi) →
      ⟨tL, a, l, vaN, uaN⟩ ∈ genLInner W maskW p_lo p_hi a ua_s vaN uaN cnt l_cur va_cur acc
  | 0, _, _, _, _, hle, hlt, _, _ => by omega
  | cnt + 1, l_cur, va_cur, acc, l, hle, hlt, hva_cur, hkey => by
    dsimp only [genLInner]
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq]
    rcases (by omega : l = l_cur ∨ l_cur + 1 ≤ l) with rfl | hgt
    · have hkL_eq : Nat.land (Nat.sub (Nat.add (Nat.land va_cur maskW) W) ua_s) maskW =
          ((va / 2 ^ (start + l)) % W + W - ua_s) % W := by
        rw [hmaskW, land_mask_eq_mod, land_mask_eq_mod, ← hW, hva_cur, nat_sub_eq, nat_add_eq]
      rw [hkL_eq]
      exact genLInner_mono W maskW p_lo p_hi a ua_s vaN uaN cnt _ _ _
        (pushLIfInSlice_self acc hkey.1 hkey.2.1 hkey.2.2)
    · have hva_next : Nat.shiftRight va_cur 1 = va / 2 ^ (start + (Nat.add l_cur 1)) := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, pow_one, hva_cur, Nat.div_div_eq_div_mul,
          ← pow_succ, nat_add_eq, ← add_assoc]
      exact genLInner_mem hW hmaskW cnt (Nat.add l_cur 1) (Nat.shiftRight va_cur 1) _
        (by rw [nat_add_eq]; omega) (by rw [nat_add_eq]; omega) hva_next hkey

private lemma genLOuter_mono (N start W maskW L_lo L_cap : ℕ) (L_many : Bool) (p_lo p_hi : ℕ) :
    ∀ (rows : List RowA) (acc : List EntryL) {e : EntryL},
      e ∈ acc → e ∈ genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rows acc
  | [], _, _, h => h
  | row :: rest, acc, _, h => by
    dsimp only [genLOuter]
    set l_hi := if L_many then Nat.sub (Nat.sub N 1) row.a
      else if Nat.ble L_cap (Nat.sub (Nat.sub N 1) row.a) then L_cap else Nat.sub (Nat.sub N 1) row.a
    cases Nat.blt l_hi L_lo
    · rw [ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
      exact genLOuter_mono N start W maskW L_lo L_cap L_many p_lo p_hi rest _
        (genLInner_mono W maskW p_lo p_hi row.a _ row.vaN row.uaN _ L_lo _ acc h)
    · rw [ite_cond_true]
      exact genLOuter_mono N start W maskW L_lo L_cap L_many p_lo p_hi rest acc h

private lemma genLOuter_mem {N start width W maskW L_lo L_cap : ℕ} {L_many : Bool}
    {p_lo p_hi tL l : ℕ} {r : RowA}
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hal_lt : r.a + l < N) (hL_in : InBucketRange L_lo L_cap L_many l)
    (hkey : let keyL := ((r.va / 2 ^ (start + l)) % W + W - (r.ua / 2 ^ start) % W) % W
      (tL = keyL ∨ (keyL ≤ 1 ∧ tL = keyL + W)) ∧ p_lo ≤ tL ∧ tL < p_hi) :
    ∀ (rows : List RowA) (acc : List EntryL), r ∈ rows →
      ⟨tL, r.a, l, r.vaN, r.uaN⟩ ∈ genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rows acc
  | [], _, hmem => by cases hmem
  | row :: rest, acc, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hrest
    · dsimp only [genLOuter]
      set max_l := Nat.sub (Nat.sub N 1) r.a
      set l_hi := if L_many then max_l else if Nat.ble L_cap max_l then L_cap else max_l
      have hl_le_hi : l ≤ l_hi := by
        have hmax : l ≤ max_l := by dsimp only [max_l]; rw [nat_sub_eq, nat_sub_eq]; omega
        dsimp only [l_hi]
        rcases hL_in.2 with hmany | hcap
        · rw [hmany, ite_cond_true]; exact hmax
        · cases hLm : L_many
          · rw [ite_cond_false]
            cases hble : Nat.ble L_cap max_l
            · rw [ite_cond_false]; exact hmax
            · rw [ite_cond_true]; exact hcap
          · rw [ite_cond_true]; exact hmax
      have hnot_blt : Nat.blt l_hi L_lo = false := by
        rw [Bool.eq_false_iff]; intro hh
        have := Nat.le_of_ble_eq_true hh
        have := hL_in.1; omega
      rw [hnot_blt, ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
      have hua_s : Nat.land (Nat.shiftRight r.ua start) maskW = (r.ua / 2 ^ start) % W := by
        rw [hmaskW, land_mask_eq_mod, ← hW, nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have hva_init : Nat.shiftRight r.va (Nat.add start L_lo) = r.va / 2 ^ (start + L_lo) := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, nat_add_eq]
      apply genLOuter_mono
      rw [hua_s]
      exact genLInner_mem hW hmaskW _ L_lo _ acc hL_in.1
        (by rw [nat_sub_eq, nat_add_eq]; omega) hva_init hkey
    · dsimp only [genLOuter]
      set l_hi := if L_many then Nat.sub (Nat.sub N 1) row.a
        else if Nat.ble L_cap (Nat.sub (Nat.sub N 1) row.a) then L_cap else Nat.sub (Nat.sub N 1) row.a
      cases Nat.blt l_hi L_lo
      · rw [ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
        exact genLOuter_mem hW hmaskW hal_lt hL_in hkey rest _ hrest
      · rw [ite_cond_true]
        exact genLOuter_mem hW hmaskW hal_lt hL_in hkey rest acc hrest

private lemma pushRIfInSlice_mono (twoN maskN W p_lo p_hi kR s d usN : ℕ) (acc : List EntryR)
    {e : EntryR} (h : e ∈ acc) : e ∈ pushRIfInSlice twoN maskN W p_lo p_hi kR s d usN acc := by
  dsimp only [pushRIfInSlice]
  set in1 := Nat.ble p_lo (Nat.add kR 2) && Nat.ble kR p_hi
  set in2 := Nat.beq kR 0 && (Nat.ble p_lo (Nat.add W 2) && Nat.ble W p_hi)
  cases in1 || in2
  · rw [ite_cond_false]; exact h
  · rw [ite_cond_true, bindStrict_eq]
    split_ifs <;> simp [h]

private lemma pushRIfInSlice_self {N twoN maskN W p_lo p_hi kR s d usN tR : ℕ} (acc : List EntryR)
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (htR : tR = kR ∨ (kR = 0 ∧ tR = W)) (hlo : p_lo ≤ tR + 2) (hhi : tR ≤ p_hi) :
    ⟨tR, s, (usN + 2 ^ N - (2 ^ d * usN) % 2 ^ N) % 2 ^ N⟩ ∈
      pushRIfInSlice twoN maskN W p_lo p_hi kR s d usN acc := by
  dsimp only [pushRIfInSlice]
  have hdiff_eq :
      Nat.land (Nat.sub (Nat.add usN twoN) (Nat.land (Nat.shiftLeft usN d) maskN)) maskN =
        (usN + 2 ^ N - (2 ^ d * usN) % 2 ^ N) % 2 ^ N := by
    rw [hmaskN, land_mask_eq_mod, land_mask_eq_mod, htwoN, nat_sub_eq, nat_add_eq,
      nat_shl_eq, Nat.shiftLeft_eq, mul_comm]
  rcases htR with rfl | ⟨hk0, htRW⟩
  · have hin1 : (Nat.ble p_lo (Nat.add tR 2) && Nat.ble tR p_hi) = true := by
      rw [Bool.and_eq_true_iff, nat_add_eq]
      exact ⟨Nat.ble_eq_true_of_le hlo, Nat.ble_eq_true_of_le hhi⟩
    rw [hin1, Bool.true_or, ite_cond_true, bindStrict_eq, hdiff_eq, ite_cond_true]
    split_ifs <;> simp
  · subst tR
    have hin2 : (Nat.beq kR 0 && (Nat.ble p_lo (Nat.add W 2) && Nat.ble W p_hi)) = true := by
      rw [hk0, Nat.beq_refl, Bool.true_and, Bool.and_eq_true_iff, nat_add_eq]
      exact ⟨Nat.ble_eq_true_of_le hlo, Nat.ble_eq_true_of_le hhi⟩
    rw [hin2, Bool.or_true, ite_cond_true, bindStrict_eq, hdiff_eq, ite_cond_true, mkEntryR_eq]
    exact List.mem_cons_self

private lemma genRInner_mono (twoN maskN start W maskW maskSW p_lo p_hi s us_s usN : ℕ) :
    ∀ (cnt d us_cur : ℕ) (acc : List EntryR) {e : EntryR},
      e ∈ acc → e ∈ genRInner twoN maskN start W maskW maskSW p_lo p_hi s us_s usN cnt d us_cur acc
  | 0, _, _, _, _, h => h
  | cnt + 1, d, us_cur, acc, _, h => by
    dsimp only [genRInner]
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq]
    exact genRInner_mono twoN maskN start W maskW maskSW p_lo p_hi s us_s usN cnt _ _ _
      (pushRIfInSlice_mono _ _ _ _ _ _ _ _ _ acc h)

private lemma genRInner_mem {N start width twoN maskN W maskW maskSW p_lo p_hi s us us_s usN tR : ℕ}
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hmaskSW : maskSW = Nat.sub (Nat.shiftLeft 1 (start + width)) 1) :
    ∀ (cnt d_cur us_cur : ℕ) (acc : List EntryR) {d : ℕ},
      d_cur ≤ d → d < d_cur + cnt →
      us_cur = (2 ^ d_cur * us) % 2 ^ (start + width) →
      (let keyR := (((2 ^ d * us) / 2 ^ start) % W + W - us_s) % W
       (tR = keyR ∨ (keyR = 0 ∧ tR = W)) ∧ p_lo ≤ tR + 2 ∧ tR ≤ p_hi) →
      ⟨tR, s, (usN + 2 ^ N - (2 ^ d * usN) % 2 ^ N) % 2 ^ N⟩ ∈
        genRInner twoN maskN start W maskW maskSW p_lo p_hi s us_s usN cnt d_cur us_cur acc
  | 0, _, _, _, _, hle, hlt, _, _ => by omega
  | cnt + 1, d_cur, us_cur, acc, d, hle, hlt, hus_cur, hkey => by
    dsimp only [genRInner]
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq]
    rcases (by omega : d = d_cur ∨ d_cur + 1 ≤ d) with rfl | hgt
    · have hshr_eq : Nat.shiftRight us_cur start = ((2 ^ d * us) / 2 ^ start) % W := by
        rw [nat_shr_eq, Nat.shiftRight_eq_div_pow, hus_cur, pow_add, ← hW,
          ← div_mod_eq_mod_mul_div (2 ^ d * us) (2 ^ start) W (by positivity) (by rw [hW]; positivity)]
      have hkR_eq : Nat.land (Nat.sub (Nat.add (Nat.shiftRight us_cur start) W) us_s) maskW =
          (((2 ^ d * us) / 2 ^ start) % W + W - us_s) % W := by
        rw [hmaskW, land_mask_eq_mod, ← hW, hshr_eq, nat_sub_eq, nat_add_eq]
      rw [hkR_eq]
      exact genRInner_mono twoN maskN start W maskW maskSW p_lo p_hi s us_s usN cnt _ _ _
        (pushRIfInSlice_self acc htwoN hmaskN hkey.1 hkey.2.1 hkey.2.2)
    · have hus_next : Nat.land (Nat.shiftLeft us_cur 1) maskSW =
          (2 ^ (Nat.add d_cur 1) * us) % 2 ^ (start + width) := by
        rw [hmaskSW, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, pow_one, hus_cur,
          Nat.mod_mul_mod, nat_add_eq, pow_succ]
        congr 1; ring
      exact genRInner_mem htwoN hmaskN hW hmaskW hmaskSW cnt (Nat.add d_cur 1) _ _
        (by rw [nat_add_eq]; omega) (by rw [nat_add_eq]; omega) hus_next hkey

private lemma genROuter_mono (N t twoN maskN start W maskW maskSW D_lo D_cap : ℕ)
    (D_many : Bool) (p_lo p_hi : ℕ) :
    ∀ (rows : List RowS) (acc : List EntryR) {e : EntryR},
      e ∈ acc → e ∈ genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rows acc
  | [], _, _, h => h
  | row :: rest, acc, _, h => by
    dsimp only [genROuter]
    set d_hi :=
      if D_many then
        let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) row.s
        if Nat.ble D_lo bound then bound else D_lo
      else D_cap
    cases Nat.blt d_hi D_lo
    · rw [ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
      exact genROuter_mono N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rest _
        (genRInner_mono twoN maskN start W maskW maskSW p_lo p_hi row.s _ row.usN _ D_lo _ acc h)
    · rw [ite_cond_true]
      exact genROuter_mono N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rest acc h

private lemma genROuter_mem {N P t start width twoN maskN W maskW maskSW D_lo D_cap : ℕ}
    {D_many : Bool} {p_lo p_hi tR d c_s : ℕ} {r : RowS}
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (hW : W = 2 ^ width) (hmaskW : maskW = Nat.sub (Nat.shiftLeft 1 width) 1)
    (hmaskSW : maskSW = Nat.sub (Nat.shiftLeft 1 (start + width)) 1)
    (hSW_eq : start + width = N + D_lo + t)
    (hSW_le_P : start + width ≤ P) (hN_le_SW : N ≤ start + width)
    (hus_def : r.us = (2 ^ r.s * c_s) % 2 ^ P) (husN_def : r.usN = r.us % 2 ^ N)
    (hD_in : InBucketRange D_lo D_cap D_many d)
    (hkey : let keyR := (((2 ^ d * r.us) / 2 ^ start) % W + W - (r.us / 2 ^ start) % W) % W
      (tR = keyR ∨ (keyR = 0 ∧ tR = W)) ∧ p_lo ≤ tR + 2 ∧ tR ≤ p_hi) :
    ∀ (rows : List RowS) (acc : List EntryR), r ∈ rows →
      ⟨tR, r.s, (r.usN + 2 ^ N - (2 ^ d * r.usN) % 2 ^ N) % 2 ^ N⟩ ∈
        genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rows acc
  | [], _, hmem => by cases hmem
  | row :: rest, acc, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hrest
    · dsimp only [genROuter]
      set d_hi :=
        if D_many then
          let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) r.s
          if Nat.ble D_lo bound then bound else D_lo
        else D_cap
      set d_eff := min d d_hi
      have hd_hi_ge : D_lo ≤ d_hi := by
        dsimp only [d_hi]
        rcases hD_in.2 with hmany | hcap
        · rw [hmany, ite_cond_true]
          cases hble : Nat.ble D_lo (Nat.sub (Nat.add (Nat.add N D_lo) t) r.s)
          · rw [ite_cond_false]
          · rw [ite_cond_true]; exact Nat.le_of_ble_eq_true hble
        · cases D_many
          · rw [ite_cond_false]; exact Nat.le_trans hD_in.1 hcap
          · rw [ite_cond_true]
            cases hble : Nat.ble D_lo (Nat.sub (Nat.add (Nat.add N D_lo) t) r.s)
            · rw [ite_cond_false]
            · rw [ite_cond_true]; exact Nat.le_of_ble_eq_true hble
      have hdeff_lo : D_lo ≤ d_eff := le_min hD_in.1 hd_hi_ge
      have hdeff_hi : d_eff ≤ d_hi := min_le_right d d_hi
      have hnot_blt : Nat.blt d_hi D_lo = false := by
        rw [Bool.eq_false_iff]; intro hh
        have := Nat.le_of_ble_eq_true hh; omega
      have hdiv_eq : ((2 ^ d_eff * r.us) / 2 ^ start) % W = ((2 ^ d * r.us) / 2 ^ start) % W ∧
          (2 ^ d_eff * r.usN) % 2 ^ N = (2 ^ d * r.usN) % 2 ^ N := by
        by_cases hle : d ≤ d_hi
        · have : d_eff = d := min_eq_left hle
          rw [this]; exact ⟨rfl, rfl⟩
        · have hmany : D_many = true := by
            rcases hD_in.2 with hm | hcap
            · exact hm
            · dsimp only [d_hi] at hle
              cases hDm : D_many
              · rw [hDm, ite_cond_false] at hle; omega
              · rfl
          have hd_hi_bound : N + D_lo + t ≤ r.s + d_hi := by
            dsimp only [d_hi]
            rw [hmany, ite_cond_true]
            set bound := Nat.sub (Nat.add (Nat.add N D_lo) t) r.s
            have hb_eq : bound = N + D_lo + t - r.s := by
              dsimp only [bound]; rw [nat_sub_eq, nat_add_eq, nat_add_eq]
            cases hble : Nat.ble D_lo bound
            · rw [ite_cond_false]
              have : ¬ D_lo ≤ bound := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
              omega
            · rw [ite_cond_true]
              have := Nat.le_of_ble_eq_true hble; omega
          have hdeff_eq : d_eff = d_hi := min_eq_right (Nat.le_of_not_ge hle)
          have hz_sw : ∀ x, start + width ≤ r.s + x → (2 ^ x * r.us) % 2 ^ (start + width) = 0 := by
            intro x hx
            rw [hus_def]
            exact two_pow_mul_inv_mod_zero hSW_le_P (by omega)
          have h1 : ((2 ^ d_eff * r.us) / 2 ^ start) % W = 0 := by
            rw [div_mod_eq_mod_mul_div _ (2 ^ start) W (by positivity) (by rw [hW]; positivity),
              hW, ← pow_add, hz_sw d_eff (by omega), Nat.zero_div]
          have h2 : ((2 ^ d * r.us) / 2 ^ start) % W = 0 := by
            rw [div_mod_eq_mod_mul_div _ (2 ^ start) W (by positivity) (by rw [hW]; positivity),
              hW, ← pow_add, hz_sw d (by omega), Nat.zero_div]
          have hz_N : ∀ x, start + width ≤ r.s + x → (2 ^ x * r.usN) % 2 ^ N = 0 := by
            intro x hx
            rw [husN_def, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hus_def]
            exact two_pow_mul_inv_mod_zero (Nat.le_trans hN_le_SW hSW_le_P) (by omega)
          rw [h1, h2, hz_N d_eff (by omega), hz_N d (by omega)]
          exact ⟨rfl, rfl⟩
      rw [hnot_blt, ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq, ← hdiv_eq.2]
      apply genROuter_mono
      have hus_s : Nat.land (Nat.shiftRight r.us start) maskW = (r.us / 2 ^ start) % W := by
        rw [hmaskW, land_mask_eq_mod, ← hW, nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have hus_init : Nat.land (Nat.shiftLeft r.us D_lo) maskSW =
          (2 ^ D_lo * r.us) % 2 ^ (start + width) := by
        rw [hmaskSW, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm]
      rw [hus_s]
      have hkey_eff : (let keyR := (((2 ^ d_eff * r.us) / 2 ^ start) % W + W - (r.us / 2 ^ start) % W) % W
          (tR = keyR ∨ (keyR = 0 ∧ tR = W)) ∧ p_lo ≤ tR + 2 ∧ tR ≤ p_hi) := by
        dsimp only at hkey ⊢
        rwa [hdiv_eq.1]
      exact genRInner_mem htwoN hmaskN hW hmaskW hmaskSW _ D_lo _ acc hdeff_lo
        (by rw [nat_sub_eq, nat_add_eq]; omega) hus_init hkey_eff
    · dsimp only [genROuter]
      set d_hi :=
        if D_many then
          let bound := Nat.sub (Nat.add (Nat.add N D_lo) t) row.s
          if Nat.ble D_lo bound then bound else D_lo
        else D_cap
      cases Nat.blt d_hi D_lo
      · rw [ite_cond_false, bindStrict_eq, bindStrict_eq, bindStrict_eq]
        exact genROuter_mem htwoN hmaskN hW hmaskW hmaskSW hSW_eq hSW_le_P hN_le_SW
          hus_def husN_def hD_in hkey rest _ hrest
      · rw [ite_cond_true]
        exact genROuter_mem htwoN hmaskN hW hmaskW hmaskSW hSW_eq hSW_le_P hN_le_SW
          hus_def husN_def hD_in hkey rest acc hrest

def checkLargeS_R3 (ctzFuel N B t twoN maskN va vaN : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | cnt + 1, l, uk_sh, uaN_sh =>
    let wz := if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l
    bindB (Nat.shiftLeft 1 wz) fun two_wz =>
    bindB (Nat.sub two_wz 1) fun mwz =>
    bindB (Nat.land (Nat.shiftRight va N) mwz) fun va_wz =>
    bindB (Nat.land (Nat.shiftRight uk_sh N) mwz) fun ua_wz =>
    (if Nat.ble (Nat.land (Nat.sub (Nat.add va_wz two_wz) ua_wz) mwz) 1 then
       fastReplay ctzFuel 3 B (Nat.land (Nat.sub (Nat.add vaN twoN) uaN_sh) maskN)
     else true) &&
    bindB (Nat.shiftLeft uk_sh 1) fun uk_sh' =>
    bindB (Nat.land (Nat.shiftLeft uaN_sh 1) maskN) fun uaN_sh' =>
    checkLargeS_R3 ctzFuel N B t twoN maskN va vaN cnt (Nat.add l 1) uk_sh' uaN_sh'

private lemma checkLargeS_R3_sound {ctzFuel N B t twoN maskN ua va vaN : ℕ}
    (htwoN : twoN = 2 ^ N) (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1)
    (hvaN : vaN = va % 2 ^ N) :
    ∀ (cnt l_cur uk_sh uaN_sh : ℕ) {l : ℕ},
      checkLargeS_R3 ctzFuel N B t twoN maskN va vaN cnt l_cur uk_sh uaN_sh = true →
      l_cur ≤ l → l < l_cur + cnt →
      uk_sh = 2 ^ l_cur * ua → uaN_sh = (2 ^ l_cur * ua) % 2 ^ N →
      let wz := min 64 (t + l)
      ((va / 2 ^ N) % 2 ^ wz + 2 ^ wz - ((2 ^ l * ua) / 2 ^ N) % 2 ^ wz) % 2 ^ wz ≤ 1 →
      riseSum 3 ((va % 2 ^ N + 2 ^ N - (2 ^ l * ua) % 2 ^ N) % 2 ^ N) ≤ B
  | 0, _, _, _, _, _, hle, hlt, _, _, _ => by omega
  | cnt + 1, l_cur, uk_sh, uaN_sh, l, hchk, hle, hlt, huk_sh, huaN_sh, hborrow => by
    dsimp only [checkLargeS_R3] at hchk
    obtain ⟨two_wz, htwo_wz, hchk⟩ := bindB_true_iff.mp hchk
    obtain ⟨mwz, hmwz, hchk⟩ := bindB_true_iff.mp hchk
    obtain ⟨va_wz, hva_wz, hchk⟩ := bindB_true_iff.mp hchk
    obtain ⟨ua_wz, hua_wz, hchk⟩ := bindB_true_iff.mp hchk
    obtain ⟨hhead, hchk⟩ := Bool.and_eq_true_iff.mp hchk
    obtain ⟨uk_sh', huk_sh', hchk⟩ := bindB_true_iff.mp hchk
    obtain ⟨uaN_sh', huaN_sh', hrec⟩ := bindB_true_iff.mp hchk
    rcases (by omega : l = l_cur ∨ l_cur + 1 ≤ l) with rfl | hgt
    · set wz_code := if Nat.ble 64 (Nat.add t l) then 64 else Nat.add t l
      have hwz_eq : wz_code = min 64 (t + l) := by
        dsimp only [wz_code]
        rw [nat_add_eq]
        cases hble : Nat.ble 64 (t + l)
        · rw [ite_cond_false]
          have : ¬ 64 ≤ t + l := fun hh => by rw [Nat.ble_eq_true_of_le hh] at hble; cases hble
          omega
        · rw [ite_cond_true]
          have := Nat.le_of_ble_eq_true hble; omega
      have htwo_eq : two_wz = 2 ^ min 64 (t + l) := by
        rw [htwo_wz, nat_shl_eq, Nat.shiftLeft_eq, one_mul, hwz_eq]
      have hmwz_eq : mwz = Nat.sub (Nat.shiftLeft 1 (min 64 (t + l))) 1 := by
        rw [hmwz, htwo_wz, hwz_eq]
      have hva_eq : va_wz = (va / 2 ^ N) % 2 ^ min 64 (t + l) := by
        rw [hva_wz, hmwz_eq, land_mask_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow]
      have hua_eq : ua_wz = ((2 ^ l * ua) / 2 ^ N) % 2 ^ min 64 (t + l) := by
        rw [hua_wz, hmwz_eq, land_mask_eq_mod, nat_shr_eq, Nat.shiftRight_eq_div_pow, huk_sh]
      have hcond_eq : Nat.land (Nat.sub (Nat.add va_wz two_wz) ua_wz) mwz =
          ((va / 2 ^ N) % 2 ^ min 64 (t + l) + 2 ^ min 64 (t + l) -
            ((2 ^ l * ua) / 2 ^ N) % 2 ^ min 64 (t + l)) % 2 ^ min 64 (t + l) := by
        rw [hmwz_eq, land_mask_eq_mod, hva_eq, hua_eq, htwo_eq, nat_sub_eq, nat_add_eq]
      have hble_t : Nat.ble (Nat.land (Nat.sub (Nat.add va_wz two_wz) ua_wz) mwz) 1 = true := by
        rw [hcond_eq]; exact Nat.ble_eq_true_of_le hborrow
      rw [hble_t, ite_cond_true] at hhead
      have hcand_eq : Nat.land (Nat.sub (Nat.add vaN twoN) uaN_sh) maskN =
          (va % 2 ^ N + 2 ^ N - (2 ^ l * ua) % 2 ^ N) % 2 ^ N := by
        rw [hmaskN, land_mask_eq_mod, hvaN, htwoN, huaN_sh, nat_sub_eq, nat_add_eq]
      rw [hcand_eq] at hhead
      exact fastReplay_sound ctzFuel 3 B _ hhead
    · have huk_next : uk_sh' = 2 ^ (Nat.add l_cur 1) * ua := by
        rw [huk_sh', nat_shl_eq, Nat.shiftLeft_eq, pow_one, huk_sh, nat_add_eq, pow_succ]; ring
      have huaN_next : uaN_sh' = (2 ^ (Nat.add l_cur 1) * ua) % 2 ^ N := by
        rw [huaN_sh', hmaskN, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, pow_one, huaN_sh,
          Nat.mod_mul_mod, nat_add_eq, pow_succ]
        congr 1; ring
      exact checkLargeS_R3_sound htwoN hmaskN hvaN cnt (Nat.add l_cur 1) uk_sh' uaN_sh' hrec
        (by rw [nat_add_eq]; omega) (by rw [nat_add_eq]; omega) huk_next huaN_next hborrow

def buildTablesR3Loop (ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN : ℕ) :
    ℕ → ℕ → ℕ → List RowA → List RowS → Option (List RowA × List RowS)
  | 0, _, _, rowsA, rowsS => some (rowsA, rowsS)
  | cnt + 1, k, c, rowsA, rowsS =>
    bindStrict none (Nat.land (Nat.shiftLeft c k) maskP) fun uk =>
    bindStrict none (Nat.land (Nat.mul 3 c) maskP) fun c_next =>
    bindStrict none (Nat.sub k 1) fun k_next =>
    bindStrict none (Nat.land uk maskN) fun uaN =>
      let rowsS' :=
        if Nat.ble 2 k && (Nat.blt sMaxPow k || Nat.ble twoPowT2 (Nat.pow 3 k)) then
          mkRowS k uk uaN :: rowsS
        else rowsS
      if Nat.ble k N then
        if Nat.ble 1 uk then
          bindStrict none (Nat.sub uk 1) fun vk =>
          bindStrict none (Nat.land vk maskN) fun vaN =>
            if fastReplay ctzFuel 3 B vaN then
              if Nat.blt k N then
                if checkLargeS_R3 ctzFuel N B t twoN maskN vk vaN
                    (Nat.sub (Nat.sub N 1) k) 1
                    (Nat.shiftLeft uk 1) (Nat.land (Nat.shiftLeft uaN 1) maskN) then
                  buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN
                    cnt k_next c_next (mkRowA k vk uk vaN uaN :: rowsA) rowsS'
                else none
              else
                buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN
                  cnt k_next c_next rowsA rowsS'
            else none
        else none
      else
        buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN
          cnt k_next c_next rowsA rowsS'

private lemma buildTablesR3Loop_mono {ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN : ℕ} :
    ∀ (cnt k c : ℕ) (rA0 rA : List RowA) (rS0 rS : List RowS),
      buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN cnt k c rA0 rS0 =
        some (rA, rS) →
      (∀ x ∈ rA0, x ∈ rA) ∧ (∀ y ∈ rS0, y ∈ rS)
  | 0, _, _, rA0, rA, rS0, rS, h => by
    injection h with hpair
    injection hpair with hA hS
    subst hA; subst hS
    exact ⟨fun _ hx => hx, fun _ hy => hy⟩
  | cnt + 1, k, c, rA0, rA, rS0, rS, h => by
    dsimp only [buildTablesR3Loop] at h
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, bindStrict_eq] at h
    have hS_sub : ∀ y ∈ rS0, y ∈
        (if Nat.ble 2 k && (Nat.blt sMaxPow k || Nat.ble twoPowT2 (Nat.pow 3 k)) then
           mkRowS k (Nat.land (Nat.shiftLeft c k) maskP)
             (Nat.land (Nat.land (Nat.shiftLeft c k) maskP) maskN) :: rS0
         else rS0) := by
      intro y hy; split_ifs <;> simp [hy]
    cases hkN : Nat.ble k N <;> rw [hkN] at h
    · rw [ite_cond_false] at h
      obtain ⟨ihA, ihS⟩ := buildTablesR3Loop_mono cnt _ _ _ rA _ rS h
      exact ⟨ihA, fun y hy => ihS y (hS_sub y hy)⟩
    · rw [ite_cond_true] at h
      cases huk1 : Nat.ble 1 (Nat.land (Nat.shiftLeft c k) maskP) <;> rw [huk1] at h
      · rw [ite_cond_false] at h; cases h
      · rw [ite_cond_true, bindStrict_eq, bindStrict_eq] at h
        cases hrep : fastReplay ctzFuel 3 B
          (Nat.land (Nat.sub (Nat.land (Nat.shiftLeft c k) maskP) 1) maskN) <;> rw [hrep] at h
        · rw [ite_cond_false] at h; cases h
        · rw [ite_cond_true] at h
          cases hklt : Nat.blt k N <;> rw [hklt] at h
          · rw [ite_cond_false] at h
            obtain ⟨ihA, ihS⟩ := buildTablesR3Loop_mono cnt _ _ _ rA _ rS h
            exact ⟨ihA, fun y hy => ihS y (hS_sub y hy)⟩
          · rw [ite_cond_true] at h
            cases hls : checkLargeS_R3 ctzFuel N B t twoN maskN
              (Nat.sub (Nat.land (Nat.shiftLeft c k) maskP) 1)
              (Nat.land (Nat.sub (Nat.land (Nat.shiftLeft c k) maskP) 1) maskN)
              (Nat.sub (Nat.sub N 1) k) 1
              (Nat.shiftLeft (Nat.land (Nat.shiftLeft c k) maskP) 1)
              (Nat.land (Nat.shiftLeft (Nat.land (Nat.land (Nat.shiftLeft c k) maskP) maskN) 1) maskN) <;>
              rw [hls] at h
            · rw [ite_cond_false] at h; cases h
            · rw [ite_cond_true] at h
              obtain ⟨ihA, ihS⟩ := buildTablesR3Loop_mono cnt _ _ _ rA _ rS h
              exact ⟨fun x hx => ihA x (List.mem_cons_of_mem _ hx),
                fun y hy => ihS y (hS_sub y hy)⟩

private lemma buildTablesR3Loop_spec {ctzFuel N B P t twoN sMaxPow twoPowT2 maskP maskN : ℕ}
    (hNP : N ≤ P) (h1P : 1 ≤ P)
    (htwoN : twoN = 2 ^ N) (htwoPowT2 : twoPowT2 = 2 ^ (t + 2))
    (hmaskP : maskP = Nat.sub (Nat.shiftLeft 1 P) 1)
    (hmaskN : maskN = Nat.sub (Nat.shiftLeft 1 N) 1) :
    ∀ (cnt k c : ℕ) (rA0 rA : List RowA) (rS0 rS : List RowS),
      cnt = k → (3 ^ k * c) % 2 ^ P = 1 →
      buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN cnt k c rA0 rS0 =
        some (rA, rS) →
      ∀ j, 1 ≤ j → j ≤ k →
        let cj := pureInvOdd (3 ^ j) P
        let uj := (2 ^ j * cj) % 2 ^ P
        (2 ≤ j → 2 ^ (t + 2) ≤ 3 ^ j → ⟨j, uj, uj % 2 ^ N⟩ ∈ rS) ∧
        (j ≤ N →
          1 ≤ uj ∧ riseSum 3 ((uj - 1) % 2 ^ N) ≤ B ∧
          (j < N →
            ⟨j, uj - 1, uj, (uj - 1) % 2 ^ N, uj % 2 ^ N⟩ ∈ rA ∧
            (∀ l, 1 ≤ l → l ≤ N - 1 - j →
              let wz := min 64 (t + l)
              (((uj - 1) / 2 ^ N) % 2 ^ wz + 2 ^ wz - ((2 ^ l * uj) / 2 ^ N) % 2 ^ wz) % 2 ^ wz ≤ 1 →
              riseSum 3 (((uj - 1) % 2 ^ N + 2 ^ N - (2 ^ l * uj) % 2 ^ N) % 2 ^ N) ≤ B)))
  | 0, k, _, _, _, _, _, hcnt, _, _, j, hj1, hjk => by omega
  | cnt + 1, k, c, rA0, rA, rS0, rS, hcnt, hinv, hloop, j, hj1, hjk => by
    dsimp only [buildTablesR3Loop] at hloop
    rw [bindStrict_eq, bindStrict_eq, bindStrict_eq, bindStrict_eq] at hloop
    set uk := Nat.land (Nat.shiftLeft c k) maskP
    set c_next := Nat.land (Nat.mul 3 c) maskP
    set k_next := Nat.sub k 1
    set uaN := Nat.land uk maskN
    have hk_next : k_next = cnt := by dsimp only [k_next]; rw [nat_sub_eq]; omega
    have hinv_next : (3 ^ k_next * c_next) % 2 ^ P = 1 := by
      have hc_eq : c_next = (3 * c) % 2 ^ P := by
        dsimp only [c_next]; rw [hmaskP, land_mask_eq_mod, nat_mul_eq]
      rw [hc_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have : 3 ^ k_next * (3 * c) = 3 ^ k * c := by
        have hk_succ : k = k_next + 1 := by omega
        conv_rhs => rw [hk_succ, pow_succ]
        ring
      rw [this, hinv]
    have hrec_call : ∃ rA1 rS1,
        (∀ x ∈ rA1, x ∈ rA) ∧ (∀ y ∈ rS1, y ∈ rS) ∧
        buildTablesR3Loop ctzFuel N B t twoN sMaxPow twoPowT2 maskP maskN
          cnt k_next c_next rA1 rS1 = some (rA, rS) := by
      cases hkN : Nat.ble k N <;> rw [hkN] at hloop
      · rw [ite_cond_false] at hloop
        obtain ⟨mA, mS⟩ := buildTablesR3Loop_mono cnt k_next c_next _ rA _ rS hloop
        exact ⟨_, _, mA, mS, hloop⟩
      · rw [ite_cond_true] at hloop
        cases huk1 : Nat.ble 1 uk <;> rw [huk1] at hloop
        · rw [ite_cond_false] at hloop; cases hloop
        · rw [ite_cond_true, bindStrict_eq, bindStrict_eq] at hloop
          cases hrep : fastReplay ctzFuel 3 B (Nat.land (Nat.sub uk 1) maskN) <;> rw [hrep] at hloop
          · rw [ite_cond_false] at hloop; cases hloop
          · rw [ite_cond_true] at hloop
            cases hklt : Nat.blt k N <;> rw [hklt] at hloop
            · rw [ite_cond_false] at hloop
              obtain ⟨mA, mS⟩ := buildTablesR3Loop_mono cnt k_next c_next _ rA _ rS hloop
              exact ⟨_, _, mA, mS, hloop⟩
            · rw [ite_cond_true] at hloop
              cases hls : checkLargeS_R3 ctzFuel N B t twoN maskN (Nat.sub uk 1)
                (Nat.land (Nat.sub uk 1) maskN) (Nat.sub (Nat.sub N 1) k) 1
                (Nat.shiftLeft uk 1) (Nat.land (Nat.shiftLeft uaN 1) maskN) <;> rw [hls] at hloop
              · rw [ite_cond_false] at hloop; cases hloop
              · rw [ite_cond_true] at hloop
                obtain ⟨mA, mS⟩ := buildTablesR3Loop_mono cnt k_next c_next _ rA _ rS hloop
                exact ⟨_, _, mA, mS, hloop⟩
    rcases (by omega : j ≤ k_next ∨ j = k) with hj_lt | rfl
    · obtain ⟨rA1, rS1, _, _, hsub⟩ := hrec_call
      exact buildTablesR3Loop_spec hNP h1P htwoN htwoPowT2 hmaskP hmaskN
        cnt k_next c_next rA1 rA rS1 rS hk_next.symm hinv_next hsub j hj1 hj_lt
    · have hc_eq : c % 2 ^ P = pureInvOdd (3 ^ j) P % 2 ^ P :=
        inv_odd_unique hinv (pureInvOdd_spec (three_pow_odd j) P h1P).1
      have huk_eq : uk = (2 ^ j * pureInvOdd (3 ^ j) P) % 2 ^ P := by
        dsimp only [uk]
        rw [hmaskP, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, mul_comm c,
          Nat.mul_mod (2 ^ j) c, hc_eq, ← Nat.mul_mod]
      have huaN_eq : uaN = uk % 2 ^ N := by
        dsimp only [uaN]
        rw [hmaskN, land_mask_eq_mod]
      dsimp only
      rw [← huk_eq]
      refine ⟨fun hj2 h3j => ?_, fun hjN => ?_⟩
      · have hS_cond : (Nat.ble 2 j && (Nat.blt sMaxPow j || Nat.ble twoPowT2 (Nat.pow 3 j))) = true := by
          rw [Bool.and_eq_true_iff]
          refine ⟨Nat.ble_eq_true_of_le hj2, ?_⟩
          rw [Bool.or_eq_true, htwoPowT2, nat_pow_eq]
          exact Or.inr (Nat.ble_eq_true_of_le h3j)
        cases hkN : Nat.ble j N <;> rw [hkN] at hloop
        · rw [ite_cond_false] at hloop
          obtain ⟨_, mS'⟩ := buildTablesR3Loop_mono cnt k_next c_next _ rA _ rS hloop
          apply mS'
          rw [hS_cond, ite_cond_true, mkRowS_eq, huaN_eq]
          exact List.mem_cons_self
        · rw [ite_cond_true] at hloop
          cases huk1 : Nat.ble 1 uk <;> rw [huk1] at hloop
          · rw [ite_cond_false] at hloop; cases hloop
          · rw [ite_cond_true, bindStrict_eq, bindStrict_eq] at hloop
            cases hrep : fastReplay ctzFuel 3 B (Nat.land (Nat.sub uk 1) maskN) <;> rw [hrep] at hloop
            · rw [ite_cond_false] at hloop; cases hloop
            · rw [ite_cond_true] at hloop
              cases hklt : Nat.blt j N <;> rw [hklt] at hloop
              · rw [ite_cond_false] at hloop
                obtain ⟨_, mS'⟩ := buildTablesR3Loop_mono cnt k_next c_next _ rA _ rS hloop
                apply mS'
                rw [hS_cond, ite_cond_true, mkRowS_eq, huaN_eq]
                exact List.mem_cons_self
              · rw [ite_cond_true] at hloop
                cases hls : checkLargeS_R3 ctzFuel N B t twoN maskN (Nat.sub uk 1)
                  (Nat.land (Nat.sub uk 1) maskN) (Nat.sub (Nat.sub N 1) j) 1
                  (Nat.shiftLeft uk 1) (Nat.land (Nat.shiftLeft uaN 1) maskN) <;> rw [hls] at hloop
                · rw [ite_cond_false] at hloop; cases hloop
                · rw [ite_cond_true] at hloop
                  obtain ⟨_, mS'⟩ := buildTablesR3Loop_mono cnt k_next c_next _ rA _ rS hloop
                  apply mS'
                  rw [hS_cond, ite_cond_true, mkRowS_eq, huaN_eq]
                  exact List.mem_cons_self
      · have hjN_b : Nat.ble j N = true := Nat.ble_eq_true_of_le hjN
        rw [hjN_b, ite_cond_true] at hloop
        cases huk1 : Nat.ble 1 uk <;> rw [huk1] at hloop
        · rw [ite_cond_false] at hloop; cases hloop
        · rw [ite_cond_true, bindStrict_eq, bindStrict_eq] at hloop
          have huk1' : 1 ≤ uk := Nat.le_of_ble_eq_true huk1
          set vk := Nat.sub uk 1
          set vaN := Nat.land vk maskN
          have hvk_eq : vk = uk - 1 := nat_sub_eq uk 1
          have hvaN_eq : vaN = (uk - 1) % 2 ^ N := by
            dsimp only [vaN]; rw [hmaskN, land_mask_eq_mod, hvk_eq]
          cases hrep : fastReplay ctzFuel 3 B vaN <;> rw [hrep] at hloop
          · rw [ite_cond_false] at hloop; cases hloop
          · rw [ite_cond_true] at hloop
            have hrs_vaN : riseSum 3 ((uk - 1) % 2 ^ N) ≤ B := by
              rw [← hvaN_eq]; exact fastReplay_sound ctzFuel 3 B vaN hrep
            refine ⟨huk1', hrs_vaN, fun hjlt => ?_⟩
            have hjlt_b : Nat.blt j N = true := Nat.ble_eq_true_of_le hjlt
            rw [hjlt_b, ite_cond_true] at hloop
            cases hls : checkLargeS_R3 ctzFuel N B t twoN maskN vk vaN
              (Nat.sub (Nat.sub N 1) j) 1
              (Nat.shiftLeft uk 1) (Nat.land (Nat.shiftLeft uaN 1) maskN) <;> rw [hls] at hloop
            · rw [ite_cond_false] at hloop; cases hloop
            · rw [ite_cond_true] at hloop
              obtain ⟨mA, _⟩ := buildTablesR3Loop_mono cnt k_next c_next _ rA _ rS hloop
              refine ⟨?_, fun l hl1 hl_max hborrow => ?_⟩
              · have hmem0 : mkRowA j vk uk vaN uaN ∈ mkRowA j vk uk vaN uaN :: rA0 :=
                  List.mem_cons_self
                have := mA _ hmem0
                rwa [mkRowA_eq, hvk_eq, hvaN_eq, huaN_eq] at this
              · rw [← hvk_eq] at hborrow ⊢
                exact checkLargeS_R3_sound htwoN hmaskN
                  (by rw [hvaN_eq, hvk_eq])
                  (Nat.sub (Nat.sub N 1) j) 1 _ _ hls hl1
                  (by rw [nat_sub_eq, nat_sub_eq]; omega)
                  (by rw [nat_shl_eq, Nat.shiftLeft_eq, pow_one, mul_comm])
                  (by rw [hmaskN, land_mask_eq_mod, nat_shl_eq, Nat.shiftLeft_eq, pow_one,
                    huaN_eq, Nat.mod_mul_mod, mul_comm])
                  hborrow

/-- Parallelizable bucket-and-key-slice in-kernel checker for `RiseCap.Valid 3 N B`. -/
def checkR3BucketSlice (N B L_lo L_cap : ℕ) (L_many : Bool)
    (D_lo D_cap : ℕ) (D_many : Bool) (p_lo_in p_hi_in : ℕ) : Bool :=
  Nat.ble 8 N && Nat.ble N B && Nat.ble 1 L_lo && Nat.ble L_lo N && Nat.ble 1 D_lo &&
  bindB p_lo_in fun p_lo =>
  bindB p_hi_in fun p_hi =>
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.add (Nat.mul 2 N) 128) fun P =>
  Nat.ble B P && Nat.ble (Nat.add t D_lo) 128 &&
  bindB (Nat.add B 64) fun ctzFuel =>
  bindB (Nat.sub N L_lo) fun start =>
  bindB (Nat.add (Nat.add L_lo D_lo) t) fun width =>
  bindB (Nat.shiftRight (Nat.add width 4) 2) fun numPasses =>
  Nat.ble 2 width &&
  bindB (Nat.sub (Nat.shiftLeft 1 P) 1) fun maskP =>
  bindB (Nat.shiftLeft 1 N) fun twoN =>
  bindB (Nat.sub twoN 1) fun maskN =>
  bindB (Nat.shiftLeft 1 width) fun W =>
  bindB (Nat.sub W 1) fun maskW =>
  bindB (Nat.sub (Nat.shiftLeft 1 (Nat.add start width)) 1) fun maskSW =>
  bindB (Nat.shiftLeft 1 (Nat.add t 2)) fun twoPowT2 =>
  bindB (invPow3Oracle B P) fun cB =>
    Nat.beq (Nat.land (Nat.mul (Nat.pow 3 B) cB) maskP) 1 &&
    match buildTablesR3Loop ctzFuel N B t twoN (Nat.add t 2) twoPowT2 maskP maskN B B cB [] [] with
    | none => false
    | some (rowsA, rowsS) =>
      let rawL := genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rowsA []
      let rawR := genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rowsS []
      let sortedL := radixPasses EntryL.key numPasses 0 rawL
      let sortedR := radixPasses EntryR.key numPasses 0 rawR
      isSortedL sortedL && isSortedR sortedR &&
      twoPtrScan ctzFuel B maskN twoN sortedL sortedR

/-- Soundness of the in-kernel 3-rise bucket/key-slice certificate checker `checkR3BucketSlice`. -/
theorem checkR3BucketSlice_sound {N B L_lo L_cap : ℕ} {L_many : Bool}
    {D_lo D_cap : ℕ} {D_many : Bool} {p_lo_in p_hi_in : ℕ}
    (h : checkR3BucketSlice N B L_lo L_cap L_many D_lo D_cap D_many p_lo_in p_hi_in = true) :
    ValidBucketSlice3 N B L_lo L_cap L_many D_lo D_cap D_many p_lo_in p_hi_in := by
  dsimp only [checkR3BucketSlice] at h
  obtain ⟨hb1, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hb1, hD1⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨hb1, hLN⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨hb1, hL1⟩ := Bool.and_eq_true_iff.mp hb1
  obtain ⟨h8N, hNB⟩ := Bool.and_eq_true_iff.mp hb1
  have h8N' : 8 ≤ N := Nat.le_of_ble_eq_true h8N
  have hNB' : N ≤ B := Nat.le_of_ble_eq_true hNB
  have hL1' : 1 ≤ L_lo := Nat.le_of_ble_eq_true hL1
  have hLN' : L_lo ≤ N := Nat.le_of_ble_eq_true hLN
  have hD1' : 1 ≤ D_lo := Nat.le_of_ble_eq_true hD1
  obtain ⟨p_lo, hp_lo_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨p_hi, hp_hi_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨t, ht_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨P, hP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨hbP, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hBP, htD128⟩ := Bool.and_eq_true_iff.mp hbP
  have hBP' : B ≤ P := Nat.le_of_ble_eq_true hBP
  have htD128' : t + D_lo ≤ 128 := by
    have := Nat.le_of_ble_eq_true htD128; rwa [nat_add_eq] at this
  obtain ⟨ctzFuel, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨start, hstart_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨width, hwidth_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨numPasses, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨hw2, h⟩ := Bool.and_eq_true_iff.mp h
  have hw2' : 2 ≤ width := Nat.le_of_ble_eq_true hw2
  obtain ⟨maskP, hmaskP_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨twoN, htwoN_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskN, hmaskN_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨W, hW_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskW, hmaskW_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨maskSW, hmaskSW_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨twoPowT2, htwoPowT2_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨cB, _, h⟩ := bindB_true_iff.mp h
  obtain ⟨hinvB_beq, h⟩ := Bool.and_eq_true_iff.mp h
  have ht_eq : t = B + 1 - N := by rw [ht_def, nat_sub_eq, nat_add_eq]
  have hP_eq : P = 2 * N + 128 := by rw [hP_def, nat_add_eq, nat_mul_eq]
  have hstart_eq : start = N - L_lo := by rw [hstart_def, nat_sub_eq]
  have hwidth_eq : width = L_lo + D_lo + t := by rw [hwidth_def, nat_add_eq, nat_add_eq]
  have htwoN_eq : twoN = 2 ^ N := by rw [htwoN_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hmaskN_eq : maskN = Nat.sub (Nat.shiftLeft 1 N) 1 := by rw [hmaskN_def, htwoN_def]
  have hW_eq : W = 2 ^ width := by rw [hW_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul]
  have hmaskW_eq : maskW = Nat.sub (Nat.shiftLeft 1 width) 1 := by rw [hmaskW_def, hW_def]
  have hmaskSW_eq : maskSW = Nat.sub (Nat.shiftLeft 1 (start + width)) 1 := by
    rw [hmaskSW_def, nat_add_eq]
  have htwoPowT2_eq : twoPowT2 = 2 ^ (t + 2) := by
    rw [htwoPowT2_def, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq]
  have hSW_eq : start + width = N + D_lo + t := by omega
  have hSW_le_P : start + width ≤ P := by omega
  have hN_le_SW : N ≤ start + width := by omega
  have hinvB : (3 ^ B * cB) % 2 ^ P = 1 := by
    have h1 := Nat.eq_of_beq_eq_true hinvB_beq
    rw [hmaskP_def, land_mask_eq_mod, nat_mul_eq, nat_pow_eq] at h1
    exact h1
  cases htables : buildTablesR3Loop ctzFuel N B t twoN (Nat.add t 2) twoPowT2 maskP maskN B B cB [] [] with
  | none => rw [htables] at h; cases h
  | some pair =>
    rcases pair with ⟨rowsA, rowsS⟩
    rw [htables] at h
    dsimp only at h
    obtain ⟨hsortLR, hscan⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hsortL, hsortR⟩ := Bool.and_eq_true_iff.mp hsortLR
    have hspec := buildTablesR3Loop_spec (by omega) (by omega) htwoN_eq htwoPowT2_eq
      hmaskP_def hmaskN_eq B B cB [] rowsA [] rowsS rfl hinvB htables
    intro n hn_odd hn_lt hL_in hD_in hp_lo hp_hi
    by_contra hgt_B
    have hgeB1 : B + 1 ≤ riseSum 3 n := Nat.lt_of_not_ge hgt_B
    obtain ⟨ha1, hl1, _, hn1_odd, hn_eq, _⟩ := riseStep_algebra hn_odd
    obtain ⟨hb1, hd1, _, hn2_odd, _, _⟩ := riseStep_algebra hn1_odd
    obtain ⟨hg1, _, _, _, _, _⟩ := riseStep_algebra hn2_odd
    set a := (riseStep n).1
    set l := fallExp n
    set b := (riseStep (riseStep n).2).1
    set d := fallExp (riseStep n).2
    set g := (riseStep (riseStep (riseStep n).2).2).1
    set s := a + b
    have ha_le_N : a ≤ N := by
      have hdvd : 2 ^ a ∣ (n + 1) := ⟨(n + 1) / 2 ^ a, hn_eq⟩
      have hpow_le : 2 ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
      have hpow_lt : 2 ^ a < 2 ^ (N + 1) := by
        have : 2 ^ (N + 1) = 2 ^ N * 2 := by rw [pow_succ]
        omega
      have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
      omega
    set c_a := pureInvOdd (3 ^ a) P
    have hca : (3 ^ a * c_a) % 2 ^ P = 1 := (pureInvOdd_spec (three_pow_odd a) P (by omega)).1
    obtain ⟨_, hspecA⟩ := hspec a ha1 (Nat.le_trans ha_le_N hNB')
    obtain ⟨hua_pos, hrs_vaN, hspecA_lt⟩ := hspecA ha_le_N
    by_cases hal : N ≤ a + l
    · have hn_va := r3_large_al hNB' hn_odd hn_lt hgeB1 (by omega) (by omega) hal hca
      rw [← hn_va] at hrs_vaN
      exact hgt_B hrs_vaN
    · have ha_lt_N : a < N := by omega
      obtain ⟨hrowA_mem, hlargeS⟩ := hspecA_lt ha_lt_N
      by_cases hs_big : B + 1 ≤ s
      · obtain ⟨hn_cand, hborrow_s⟩ :=
          r3_large_s hNB' hn_odd hn_lt hgeB1 ha_lt_N (by omega) hs_big hca
        rw [← ht_eq] at hborrow_s
        have hrs_s := hlargeS l hl1 (by omega) hborrow_s
        rw [← hn_cand] at hrs_s
        exact hgt_B hrs_s
      · have hs_le_B : s ≤ B := by omega
        by_cases h3s_small : 3 ^ s < 2 ^ (t + 2)
        · have ht2 : t + 2 = B + 3 - N := by omega
          rw [ht2] at h3s_small
          exact hgt_B (small_s_bound_r3 hNB' hn_odd hn_lt ha_lt_N h3s_small)
        · have h3s_ge : 2 ^ (t + 2) ≤ 3 ^ s := Nat.le_of_not_lt h3s_small
          obtain ⟨hrowS_mem, _⟩ := hspec s (by omega) hs_le_B
          have hrowS_in : ⟨s, (2 ^ s * pureInvOdd (3 ^ s) P) % 2 ^ P,
              ((2 ^ s * pureInvOdd (3 ^ s) P) % 2 ^ P) % 2 ^ N⟩ ∈ rowsS :=
            hrowS_mem (by omega) h3s_ge
          set c_s := pureInvOdd (3 ^ s) P
          have hcs : (3 ^ s * c_s) % 2 ^ P = 1 := (pureInvOdd_spec (three_pow_odd s) P (by omega)).1
          have hl_lo : L_lo ≤ l := hL_in.1
          have hd_lo : D_lo ≤ d := hD_in.1
          set M := start + l + width
          have hrs_eq : riseSum 3 n = a + b + g := by
            change a + (b + (g + 0)) = a + b + g; omega
          have hMP : M ≤ P := by omega
          have hMag : M ≤ a + b + g + l + d := by omega
          have hcong := r3_extract_cong hn_odd hMP hMag hca hcs hua_pos
          obtain ⟨hn_cand, hborrow4⟩ := window_borrow_r3 hn_lt (by omega) hcong
          rw [← hW_eq] at hborrow4
          set ua := (2 ^ a * c_a) % 2 ^ P
          set va := ua - 1
          set us := (2 ^ s * c_s) % 2 ^ P
          set keyL := ((va / 2 ^ (start + l)) % W + W - (ua / 2 ^ start) % W) % W
          set keyR := (((2 ^ d * us) / 2 ^ start) % W + W - (us / 2 ^ start) % W) % W
          have hW4 : 4 ≤ W := by
            rw [hW_eq]
            calc 4 = 2 ^ 2 := rfl
              _ ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) hw2'
          obtain ⟨htL_cases, htR_cases, hle1, hle2⟩ :=
            emit_keys_cover hW4 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hborrow4
          set tL := targetKeyL W keyL keyR
          set tR := targetKeyR W keyL keyR
          have htL_canon : canonTargetKeyL N B L_lo D_lo n = tL := by
            dsimp only [canonTargetKeyL, tL, keyL, keyR, va, ua, us, c_a, c_s, s, a, l, b, d]
            rw [← hP_eq, ← hstart_eq, ← ht_eq, ← hwidth_eq, ← hW_eq]
          rw [← hp_lo_def, htL_canon] at hp_lo
          rw [← hp_hi_def, htL_canon] at hp_hi
          have hal_lt_N : a + l < N := Nat.lt_of_not_ge hal
          have heL_raw : ⟨tL, a, l, va % 2 ^ N, ua % 2 ^ N⟩ ∈
              genLOuter N start W maskW L_lo L_cap L_many p_lo p_hi rowsA [] :=
            @genLOuter_mem N start width W maskW L_lo L_cap L_many p_lo p_hi tL l
              ⟨a, va, ua, va % 2 ^ N, ua % 2 ^ N⟩ hW_eq hmaskW_eq
              hal_lt_N hL_in ⟨htL_cases, hp_lo, hp_hi⟩ rowsA [] hrowA_mem
          have hp_lo_tR : p_lo ≤ tR + 2 :=
            (fun (plo tl tr : ℕ) (h1 : plo ≤ tl) (h2 : tl ≤ tr + 2) => by omega) p_lo tL tR hp_lo hle2
          have htR_p_hi : tR ≤ p_hi :=
            (fun (phi tl tr : ℕ) (h1 : tl < phi) (h2 : tr ≤ tl + 1) => by omega) p_hi tL tR hp_hi hle1
          have heR_raw : ⟨tR, s, (us % 2 ^ N + 2 ^ N - (2 ^ d * (us % 2 ^ N)) % 2 ^ N) % 2 ^ N⟩ ∈
              genROuter N t twoN maskN start W maskW maskSW D_lo D_cap D_many p_lo p_hi rowsS [] :=
            @genROuter_mem N P t start width twoN maskN W maskW maskSW D_lo D_cap D_many
              p_lo p_hi tR d c_s ⟨s, us, us % 2 ^ N⟩
              htwoN_eq hmaskN_eq hW_eq hmaskW_eq hmaskSW_eq
              hSW_eq hSW_le_P hN_le_SW rfl rfl hD_in
              ⟨htR_cases, hp_lo_tR, htR_p_hi⟩ rowsS [] hrowS_in
          have heL_sorted := mem_radixPasses EntryL.key numPasses 0 _ heL_raw
          have heR_sorted := mem_radixPasses EntryR.key numPasses 0 _ heR_raw
          have hrep_cand := twoPtrScan_sound
            (eL := ⟨tL, a, l, va % 2 ^ N, ua % 2 ^ N⟩)
            (eR := ⟨tR, s, (us % 2 ^ N + 2 ^ N - (2 ^ d * (us % 2 ^ N)) % 2 ^ N) % 2 ^ N⟩)
            hle1 hle2 (Nat.add_le_add_left hb1 a)
            hsortL hsortR hscan heL_sorted heR_sorted
          dsimp only at hrep_cand
          have hcand_eq : Nat.land (Nat.add (va % 2 ^ N)
              (Nat.shiftLeft (Nat.sub (Nat.add
                ((us % 2 ^ N + 2 ^ N - (2 ^ d * (us % 2 ^ N)) % 2 ^ N) % 2 ^ N) twoN)
                (ua % 2 ^ N)) l)) maskN = n := by
            rw [hmaskN_eq, land_mask_eq_mod, htwoN_eq, nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq,
              mul_comm _ (2 ^ l), nat_sub_eq, nat_add_eq]
            exact hn_cand.symm
          rw [hcand_eq] at hrep_cand
          exact hgt_B (fastReplay_sound ctzFuel 3 B n hrep_cand)

/-- Four-bucket in-kernel 3-rise certificate checker splitting fall exponents at `H ≥ 2`. -/
def checkR3 (N B H : ℕ) : Bool :=
  Nat.ble 2 H &&
  bindB (Nat.sub (Nat.add B 1) N) fun t =>
  bindB (Nat.sub H 1) fun Hm1 =>
    checkR3BucketSlice N B 1 Hm1 false 1 Hm1 false 0 (Nat.add (Nat.shiftLeft 1 (Nat.add 2 t)) 2) &&
    checkR3BucketSlice N B 1 Hm1 false H H true 0
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add 1 H) t)) 2) &&
    checkR3BucketSlice N B H H true 1 Hm1 false 0
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add H 1) t)) 2) &&
    checkR3BucketSlice N B H H true H H true 0
      (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add H H) t)) 2)

/-- Soundness of the in-kernel 3-rise certificate checker `checkR3`. -/
theorem checkR3_sound {N B H : ℕ} (h : checkR3 N B H = true) : RiseCap.Valid 3 N B := by
  dsimp only [checkR3] at h
  obtain ⟨hH2, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨t, ht_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨Hm1, hHm1_def, h⟩ := bindB_true_iff.mp h
  obtain ⟨h012, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h01, h2⟩ := Bool.and_eq_true_iff.mp h012
  obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h01
  have hH2' : 2 ≤ H := Nat.le_of_ble_eq_true hH2
  have ht_eq : t = B + 1 - N := by rw [ht_def, nat_sub_eq, nat_add_eq]
  have hHm1_eq : Hm1 = H - 1 := by rw [hHm1_def, nat_sub_eq]
  rw [hHm1_eq] at h0 h1 h2
  have s0 := checkR3BucketSlice_sound h0
  have s1 := checkR3BucketSlice_sound h1
  have s2 := checkR3BucketSlice_sound h2
  have s3 := checkR3BucketSlice_sound h3
  have p0 : Nat.add (Nat.shiftLeft 1 (Nat.add 2 t)) 2 = 2 ^ (1 + 1 + (B + 1 - N)) + 2 := by
    rw [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq, ht_eq]
  have p1 : Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add 1 H) t)) 2 = 2 ^ (1 + H + (B + 1 - N)) + 2 := by
    rw [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq, nat_add_eq, ht_eq]
  have p2 : Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add H 1) t)) 2 = 2 ^ (H + 1 + (B + 1 - N)) + 2 := by
    rw [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq, nat_add_eq, ht_eq]
  have p3 : Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.add H H) t)) 2 = 2 ^ (H + H + (B + 1 - N)) + 2 := by
    rw [nat_add_eq, nat_shl_eq, Nat.shiftLeft_eq, one_mul, nat_add_eq, nat_add_eq, ht_eq]
  rw [p0] at s0; rw [p1] at s1; rw [p2] at s2; rw [p3] at s3
  exact validBuckets3_to_valid hH2' s0 s1 s2 s3

/-! ## Part 6: Verified In-Kernel 2-Rise and 3-Rise Certificates (`decide +kernel`) -/

/-- Monotonicity of `RiseCap.Valid` in both bit-width `N` (antitone) and cap `B` (monotone). -/
theorem riseCap_mono_N_B {r N₁ N₂ B₁ B₂ : ℕ}
    (h : RiseCap.Valid r N₂ B₁) (hN : N₁ ≤ N₂) (hB : B₁ ≤ B₂) :
    RiseCap.Valid r N₁ B₂ :=
  fun n hn hlt =>
    Nat.le_trans (h n hn (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hN))) hB

/-! ### 2-Rise Certificates (`r = 2`) -/

private theorem c2_54_58 : checkR2 54 58 = true := by decide +kernel

theorem riseCap_2_54_58 : RiseCap.Valid 2 54 58 :=
  checkR2_sound c2_54_58

private theorem c2_123_128 : checkR2 123 128 = true := by decide +kernel

theorem riseCap_2_123_128 : RiseCap.Valid 2 123 128 :=
  checkR2_sound c2_123_128

private theorem c2_315_322 : checkR2 315 322 = true := by decide +kernel

theorem riseCap_2_315_322 : RiseCap.Valid 2 315 322 :=
  checkR2_sound c2_315_322

private theorem c2_504_514 : checkR2 504 514 = true := by decide +kernel

theorem riseCap_2_504_514 : RiseCap.Valid 2 504 514 :=
  checkR2_sound c2_504_514

private theorem c2_807_819 : checkR2 807 819 = true := by decide +kernel

theorem riseCap_2_807_819 : RiseCap.Valid 2 807 819 :=
  checkR2_sound c2_807_819

private theorem c2_835_842 : checkR2 835 842 = true := by decide +kernel

theorem riseCap_2_835_842 : RiseCap.Valid 2 835 842 :=
  checkR2_sound c2_835_842

private theorem c2_1111_1120_0 : checkR2Range 1111 1120 0 1000 = true := by decide +kernel
private theorem c2_1111_1120_1 : checkR2Range 1111 1120 1000 1111 = true := by decide +kernel

theorem riseCap_2_1111_1120 : RiseCap.Valid 2 1111 1120 :=
  validRange2_to_valid
    (validRange2_join
      (checkR2Range_sound c2_1111_1120_0)
      (checkR2Range_sound c2_1111_1120_1))

private theorem c2_1344_1352_0 : checkR2Range 1344 1352 0 1000 = true := by decide +kernel
private theorem c2_1344_1352_1 : checkR2Range 1344 1352 1000 1344 = true := by decide +kernel

theorem riseCap_2_1344_1352 : RiseCap.Valid 2 1344 1352 :=
  validRange2_to_valid
    (validRange2_join
      (checkR2Range_sound c2_1344_1352_0)
      (checkR2Range_sound c2_1344_1352_1))

private theorem c2_1900_1915_0 : checkR2Range 1900 1915 0 1000 = true := by decide +kernel
private theorem c2_1900_1915_1 : checkR2Range 1900 1915 1000 1900 = true := by decide +kernel

theorem riseCap_2_1900_1915 : RiseCap.Valid 2 1900 1915 :=
  validRange2_to_valid
    (validRange2_join
      (checkR2Range_sound c2_1900_1915_0)
      (checkR2Range_sound c2_1900_1915_1))

private theorem c2_2164_2174_0 : checkR2Range 2164 2174 0 1000 = true := by decide +kernel
private theorem c2_2164_2174_1 : checkR2Range 2164 2174 1000 2000 = true := by decide +kernel
private theorem c2_2164_2174_2 : checkR2Range 2164 2174 2000 2164 = true := by decide +kernel

theorem riseCap_2_2164_2174 : RiseCap.Valid 2 2164 2174 :=
  validRange2_to_valid
    (validRange2_join
      (checkR2Range_sound c2_2164_2174_0)
      (validRange2_join
        (checkR2Range_sound c2_2164_2174_1)
        (checkR2Range_sound c2_2164_2174_2)))

private theorem c2_3485_3494_0 : checkR2Range 3485 3494 0 1000 = true := by decide +kernel
private theorem c2_3485_3494_1 : checkR2Range 3485 3494 1000 2000 = true := by decide +kernel
private theorem c2_3485_3494_2 : checkR2Range 3485 3494 2000 3000 = true := by decide +kernel
private theorem c2_3485_3494_3 : checkR2Range 3485 3494 3000 3485 = true := by decide +kernel

theorem riseCap_2_3485_3494 : RiseCap.Valid 2 3485 3494 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (checkR2Range_sound c2_3485_3494_0)
        (checkR2Range_sound c2_3485_3494_1))
      (validRange2_join
        (checkR2Range_sound c2_3485_3494_2)
        (checkR2Range_sound c2_3485_3494_3)))

private theorem c2_4273_4292_0 : checkR2Range 4273 4292 0 1000 = true := by decide +kernel
private theorem c2_4273_4292_1 : checkR2Range 4273 4292 1000 2000 = true := by decide +kernel
private theorem c2_4273_4292_2 : checkR2Range 4273 4292 2000 3000 = true := by decide +kernel
private theorem c2_4273_4292_3 : checkR2Range 4273 4292 3000 4000 = true := by decide +kernel
private theorem c2_4273_4292_4 : checkR2Range 4273 4292 4000 4273 = true := by decide +kernel

theorem riseCap_2_4273_4292 : RiseCap.Valid 2 4273 4292 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (checkR2Range_sound c2_4273_4292_0)
        (checkR2Range_sound c2_4273_4292_1))
      (validRange2_join
        (checkR2Range_sound c2_4273_4292_2)
        (validRange2_join
          (checkR2Range_sound c2_4273_4292_3)
          (checkR2Range_sound c2_4273_4292_4))))

private theorem c2_5613_5626_0 : checkR2Range 5613 5626 0 1000 = true := by decide +kernel
private theorem c2_5613_5626_1 : checkR2Range 5613 5626 1000 2000 = true := by decide +kernel
private theorem c2_5613_5626_2 : checkR2Range 5613 5626 2000 3000 = true := by decide +kernel
private theorem c2_5613_5626_3 : checkR2Range 5613 5626 3000 4000 = true := by decide +kernel
private theorem c2_5613_5626_4 : checkR2Range 5613 5626 4000 5000 = true := by decide +kernel
private theorem c2_5613_5626_5 : checkR2Range 5613 5626 5000 5613 = true := by decide +kernel

theorem riseCap_2_5613_5626 : RiseCap.Valid 2 5613 5626 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (checkR2Range_sound c2_5613_5626_0)
        (validRange2_join
          (checkR2Range_sound c2_5613_5626_1)
          (checkR2Range_sound c2_5613_5626_2)))
      (validRange2_join
        (checkR2Range_sound c2_5613_5626_3)
        (validRange2_join
          (checkR2Range_sound c2_5613_5626_4)
          (checkR2Range_sound c2_5613_5626_5))))

private theorem c2_6978_6997_0 : checkR2Range 6978 6997 0 1000 = true := by decide +kernel
private theorem c2_6978_6997_1 : checkR2Range 6978 6997 1000 2000 = true := by decide +kernel
private theorem c2_6978_6997_2 : checkR2Range 6978 6997 2000 3000 = true := by decide +kernel
private theorem c2_6978_6997_3 : checkR2Range 6978 6997 3000 4000 = true := by decide +kernel
private theorem c2_6978_6997_4 : checkR2Range 6978 6997 4000 5000 = true := by decide +kernel
private theorem c2_6978_6997_5 : checkR2Range 6978 6997 5000 6000 = true := by decide +kernel
private theorem c2_6978_6997_6 : checkR2Range 6978 6997 6000 6978 = true := by decide +kernel

theorem riseCap_2_6978_6997 : RiseCap.Valid 2 6978 6997 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (checkR2Range_sound c2_6978_6997_0)
        (validRange2_join
          (checkR2Range_sound c2_6978_6997_1)
          (checkR2Range_sound c2_6978_6997_2)))
      (validRange2_join
        (validRange2_join
          (checkR2Range_sound c2_6978_6997_3)
          (checkR2Range_sound c2_6978_6997_4))
        (validRange2_join
          (checkR2Range_sound c2_6978_6997_5)
          (checkR2Range_sound c2_6978_6997_6))))

private theorem c2_9040_9054_0 : checkR2Range 9040 9054 0 1000 = true := by decide +kernel
private theorem c2_9040_9054_1 : checkR2Range 9040 9054 1000 2000 = true := by decide +kernel
private theorem c2_9040_9054_2 : checkR2Range 9040 9054 2000 3000 = true := by decide +kernel
private theorem c2_9040_9054_3 : checkR2Range 9040 9054 3000 4000 = true := by decide +kernel
private theorem c2_9040_9054_4 : checkR2Range 9040 9054 4000 5000 = true := by decide +kernel
private theorem c2_9040_9054_5 : checkR2Range 9040 9054 5000 6000 = true := by decide +kernel
private theorem c2_9040_9054_6 : checkR2Range 9040 9054 6000 7000 = true := by decide +kernel
private theorem c2_9040_9054_7 : checkR2Range 9040 9054 7000 8000 = true := by decide +kernel
private theorem c2_9040_9054_8 : checkR2Range 9040 9054 8000 9000 = true := by decide +kernel
private theorem c2_9040_9054_9 : checkR2Range 9040 9054 9000 9040 = true := by decide +kernel

theorem riseCap_2_9040_9054 : RiseCap.Valid 2 9040 9054 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (validRange2_join
          (checkR2Range_sound c2_9040_9054_0)
          (checkR2Range_sound c2_9040_9054_1))
        (validRange2_join
          (checkR2Range_sound c2_9040_9054_2)
          (validRange2_join
            (checkR2Range_sound c2_9040_9054_3)
            (checkR2Range_sound c2_9040_9054_4))))
      (validRange2_join
        (validRange2_join
          (checkR2Range_sound c2_9040_9054_5)
          (checkR2Range_sound c2_9040_9054_6))
        (validRange2_join
          (checkR2Range_sound c2_9040_9054_7)
          (validRange2_join
            (checkR2Range_sound c2_9040_9054_8)
            (checkR2Range_sound c2_9040_9054_9)))))

private theorem c2_11665_11686_0 : checkR2Range 11665 11686 0 1000 = true := by decide +kernel
private theorem c2_11665_11686_1 : checkR2Range 11665 11686 1000 2000 = true := by decide +kernel
private theorem c2_11665_11686_2 : checkR2Range 11665 11686 2000 3000 = true := by decide +kernel
private theorem c2_11665_11686_3 : checkR2Range 11665 11686 3000 4000 = true := by decide +kernel
private theorem c2_11665_11686_4 : checkR2Range 11665 11686 4000 5000 = true := by decide +kernel
private theorem c2_11665_11686_5 : checkR2Range 11665 11686 5000 6000 = true := by decide +kernel
private theorem c2_11665_11686_6 : checkR2Range 11665 11686 6000 7000 = true := by decide +kernel
private theorem c2_11665_11686_7 : checkR2Range 11665 11686 7000 8000 = true := by decide +kernel
private theorem c2_11665_11686_8 : checkR2Range 11665 11686 8000 9000 = true := by decide +kernel
private theorem c2_11665_11686_9 : checkR2Range 11665 11686 9000 10000 = true := by decide +kernel
private theorem c2_11665_11686_10 : checkR2Range 11665 11686 10000 11000 = true := by decide +kernel
private theorem c2_11665_11686_11 : checkR2Range 11665 11686 11000 11665 = true := by decide +kernel

theorem riseCap_2_11665_11686 : RiseCap.Valid 2 11665 11686 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (validRange2_join
          (checkR2Range_sound c2_11665_11686_0)
          (validRange2_join
            (checkR2Range_sound c2_11665_11686_1)
            (checkR2Range_sound c2_11665_11686_2)))
        (validRange2_join
          (checkR2Range_sound c2_11665_11686_3)
          (validRange2_join
            (checkR2Range_sound c2_11665_11686_4)
            (checkR2Range_sound c2_11665_11686_5))))
      (validRange2_join
        (validRange2_join
          (checkR2Range_sound c2_11665_11686_6)
          (validRange2_join
            (checkR2Range_sound c2_11665_11686_7)
            (checkR2Range_sound c2_11665_11686_8)))
        (validRange2_join
          (checkR2Range_sound c2_11665_11686_9)
          (validRange2_join
            (checkR2Range_sound c2_11665_11686_10)
            (checkR2Range_sound c2_11665_11686_11)))))

private theorem c2_14558_14573_0 : checkR2Range 14558 14573 0 1000 = true := by decide +kernel
private theorem c2_14558_14573_1 : checkR2Range 14558 14573 1000 2000 = true := by decide +kernel
private theorem c2_14558_14573_2 : checkR2Range 14558 14573 2000 3000 = true := by decide +kernel
private theorem c2_14558_14573_3 : checkR2Range 14558 14573 3000 4000 = true := by decide +kernel
private theorem c2_14558_14573_4 : checkR2Range 14558 14573 4000 5000 = true := by decide +kernel
private theorem c2_14558_14573_5 : checkR2Range 14558 14573 5000 6000 = true := by decide +kernel
private theorem c2_14558_14573_6 : checkR2Range 14558 14573 6000 7000 = true := by decide +kernel
private theorem c2_14558_14573_7 : checkR2Range 14558 14573 7000 8000 = true := by decide +kernel
private theorem c2_14558_14573_8 : checkR2Range 14558 14573 8000 9000 = true := by decide +kernel
private theorem c2_14558_14573_9 : checkR2Range 14558 14573 9000 10000 = true := by decide +kernel
private theorem c2_14558_14573_10 : checkR2Range 14558 14573 10000 11000 = true := by decide +kernel
private theorem c2_14558_14573_11 : checkR2Range 14558 14573 11000 12000 = true := by decide +kernel
private theorem c2_14558_14573_12 : checkR2Range 14558 14573 12000 13000 = true := by decide +kernel
private theorem c2_14558_14573_13 : checkR2Range 14558 14573 13000 14000 = true := by decide +kernel
private theorem c2_14558_14573_14 : checkR2Range 14558 14573 14000 14558 = true := by decide +kernel

theorem riseCap_2_14558_14573 : RiseCap.Valid 2 14558 14573 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (validRange2_join
          (checkR2Range_sound c2_14558_14573_0)
          (validRange2_join
            (checkR2Range_sound c2_14558_14573_1)
            (checkR2Range_sound c2_14558_14573_2)))
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_14558_14573_3)
            (checkR2Range_sound c2_14558_14573_4))
          (validRange2_join
            (checkR2Range_sound c2_14558_14573_5)
            (checkR2Range_sound c2_14558_14573_6))))
      (validRange2_join
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_14558_14573_7)
            (checkR2Range_sound c2_14558_14573_8))
          (validRange2_join
            (checkR2Range_sound c2_14558_14573_9)
            (checkR2Range_sound c2_14558_14573_10)))
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_14558_14573_11)
            (checkR2Range_sound c2_14558_14573_12))
          (validRange2_join
            (checkR2Range_sound c2_14558_14573_13)
            (checkR2Range_sound c2_14558_14573_14)))))

private theorem c2_17985_18007_0 : checkR2Range 17985 18007 0 1000 = true := by decide +kernel
private theorem c2_17985_18007_1 : checkR2Range 17985 18007 1000 2000 = true := by decide +kernel
private theorem c2_17985_18007_2 : checkR2Range 17985 18007 2000 3000 = true := by decide +kernel
private theorem c2_17985_18007_3 : checkR2Range 17985 18007 3000 4000 = true := by decide +kernel
private theorem c2_17985_18007_4 : checkR2Range 17985 18007 4000 5000 = true := by decide +kernel
private theorem c2_17985_18007_5 : checkR2Range 17985 18007 5000 6000 = true := by decide +kernel
private theorem c2_17985_18007_6 : checkR2Range 17985 18007 6000 7000 = true := by decide +kernel
private theorem c2_17985_18007_7 : checkR2Range 17985 18007 7000 8000 = true := by decide +kernel
private theorem c2_17985_18007_8 : checkR2Range 17985 18007 8000 9000 = true := by decide +kernel
private theorem c2_17985_18007_9 : checkR2Range 17985 18007 9000 10000 = true := by decide +kernel
private theorem c2_17985_18007_10 : checkR2Range 17985 18007 10000 11000 = true := by decide +kernel
private theorem c2_17985_18007_11 : checkR2Range 17985 18007 11000 12000 = true := by decide +kernel
private theorem c2_17985_18007_12 : checkR2Range 17985 18007 12000 13000 = true := by decide +kernel
private theorem c2_17985_18007_13 : checkR2Range 17985 18007 13000 14000 = true := by decide +kernel
private theorem c2_17985_18007_14 : checkR2Range 17985 18007 14000 15000 = true := by decide +kernel
private theorem c2_17985_18007_15 : checkR2Range 17985 18007 15000 16000 = true := by decide +kernel
private theorem c2_17985_18007_16 : checkR2Range 17985 18007 16000 17000 = true := by decide +kernel
private theorem c2_17985_18007_17 : checkR2Range 17985 18007 17000 17985 = true := by decide +kernel

theorem riseCap_2_17985_18007 : RiseCap.Valid 2 17985 18007 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_17985_18007_0)
            (checkR2Range_sound c2_17985_18007_1))
          (validRange2_join
            (checkR2Range_sound c2_17985_18007_2)
            (checkR2Range_sound c2_17985_18007_3)))
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_17985_18007_4)
            (checkR2Range_sound c2_17985_18007_5))
          (validRange2_join
            (checkR2Range_sound c2_17985_18007_6)
            (validRange2_join
              (checkR2Range_sound c2_17985_18007_7)
              (checkR2Range_sound c2_17985_18007_8)))))
      (validRange2_join
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_17985_18007_9)
            (checkR2Range_sound c2_17985_18007_10))
          (validRange2_join
            (checkR2Range_sound c2_17985_18007_11)
            (checkR2Range_sound c2_17985_18007_12)))
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_17985_18007_13)
            (checkR2Range_sound c2_17985_18007_14))
          (validRange2_join
            (checkR2Range_sound c2_17985_18007_15)
            (validRange2_join
              (checkR2Range_sound c2_17985_18007_16)
              (checkR2Range_sound c2_17985_18007_17))))))

private theorem c2_24305_24328_0 : checkR2Range 24305 24328 0 1000 = true := by decide +kernel
private theorem c2_24305_24328_1 : checkR2Range 24305 24328 1000 2000 = true := by decide +kernel
private theorem c2_24305_24328_2 : checkR2Range 24305 24328 2000 3000 = true := by decide +kernel
private theorem c2_24305_24328_3 : checkR2Range 24305 24328 3000 4000 = true := by decide +kernel
private theorem c2_24305_24328_4 : checkR2Range 24305 24328 4000 5000 = true := by decide +kernel
private theorem c2_24305_24328_5 : checkR2Range 24305 24328 5000 6000 = true := by decide +kernel
private theorem c2_24305_24328_6 : checkR2Range 24305 24328 6000 7000 = true := by decide +kernel
private theorem c2_24305_24328_7 : checkR2Range 24305 24328 7000 8000 = true := by decide +kernel
private theorem c2_24305_24328_8 : checkR2Range 24305 24328 8000 9000 = true := by decide +kernel
private theorem c2_24305_24328_9 : checkR2Range 24305 24328 9000 10000 = true := by decide +kernel
private theorem c2_24305_24328_10 : checkR2Range 24305 24328 10000 11000 = true := by decide +kernel
private theorem c2_24305_24328_11 : checkR2Range 24305 24328 11000 12000 = true := by decide +kernel
private theorem c2_24305_24328_12 : checkR2Range 24305 24328 12000 13000 = true := by decide +kernel
private theorem c2_24305_24328_13 : checkR2Range 24305 24328 13000 14000 = true := by decide +kernel
private theorem c2_24305_24328_14 : checkR2Range 24305 24328 14000 15000 = true := by decide +kernel
private theorem c2_24305_24328_15 : checkR2Range 24305 24328 15000 16000 = true := by decide +kernel
private theorem c2_24305_24328_16 : checkR2Range 24305 24328 16000 17000 = true := by decide +kernel
private theorem c2_24305_24328_17 : checkR2Range 24305 24328 17000 18000 = true := by decide +kernel
private theorem c2_24305_24328_18 : checkR2Range 24305 24328 18000 19000 = true := by decide +kernel
private theorem c2_24305_24328_19 : checkR2Range 24305 24328 19000 20000 = true := by decide +kernel
private theorem c2_24305_24328_20 : checkR2Range 24305 24328 20000 21000 = true := by decide +kernel
private theorem c2_24305_24328_21 : checkR2Range 24305 24328 21000 22000 = true := by decide +kernel
private theorem c2_24305_24328_22 : checkR2Range 24305 24328 22000 23000 = true := by decide +kernel
private theorem c2_24305_24328_23 : checkR2Range 24305 24328 23000 24000 = true := by decide +kernel
private theorem c2_24305_24328_24 : checkR2Range 24305 24328 24000 24305 = true := by decide +kernel

theorem riseCap_2_24305_24328 : RiseCap.Valid 2 24305 24328 :=
  validRange2_to_valid
    (validRange2_join
      (validRange2_join
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_24305_24328_0)
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_1)
              (checkR2Range_sound c2_24305_24328_2)))
          (validRange2_join
            (checkR2Range_sound c2_24305_24328_3)
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_4)
              (checkR2Range_sound c2_24305_24328_5))))
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_24305_24328_6)
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_7)
              (checkR2Range_sound c2_24305_24328_8)))
          (validRange2_join
            (checkR2Range_sound c2_24305_24328_9)
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_10)
              (checkR2Range_sound c2_24305_24328_11)))))
      (validRange2_join
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_24305_24328_12)
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_13)
              (checkR2Range_sound c2_24305_24328_14)))
          (validRange2_join
            (checkR2Range_sound c2_24305_24328_15)
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_16)
              (checkR2Range_sound c2_24305_24328_17))))
        (validRange2_join
          (validRange2_join
            (checkR2Range_sound c2_24305_24328_18)
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_19)
              (checkR2Range_sound c2_24305_24328_20)))
          (validRange2_join
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_21)
              (checkR2Range_sound c2_24305_24328_22))
            (validRange2_join
              (checkR2Range_sound c2_24305_24328_23)
              (checkR2Range_sound c2_24305_24328_24))))))

theorem riseCap_2_54_59 : RiseCap.Valid 2 54 59 :=
  riseCap_mono_N_B riseCap_2_54_58 (by decide) (by decide)

theorem riseCap_2_83_131 : RiseCap.Valid 2 83 131 :=
  riseCap_mono_N_B riseCap_2_123_128 (by decide) (by decide)

theorem riseCap_2_315_323 : RiseCap.Valid 2 315 323 :=
  riseCap_mono_N_B riseCap_2_315_322 (by decide) (by decide)

theorem riseCap_2_1107_1120 : RiseCap.Valid 2 1107 1120 :=
  riseCap_mono_N_B riseCap_2_1111_1120 (by decide) (by decide)

/-! ### 3-Rise Certificates (`r = 3`) -/

private theorem c3_36_47_00 : checkR3BucketSlice 36 47 1 5 false 1 5 false 0 16386 = true := by
  decide +kernel
private theorem c3_36_47_01 : checkR3BucketSlice 36 47 1 5 false 6 6 true 0 524290 = true := by
  decide +kernel
private theorem c3_36_47_10 : checkR3BucketSlice 36 47 6 6 true 1 5 false 0 524290 = true := by
  decide +kernel
private theorem c3_36_47_11 : checkR3BucketSlice 36 47 6 6 true 6 6 true 0 16777218 = true := by
  decide +kernel

theorem riseCap_3_36_47 : RiseCap.Valid 3 36 47 :=
  validBuckets3_to_valid (H := 6) (by decide)
    (checkR3BucketSlice_sound c3_36_47_00)
    (checkR3BucketSlice_sound c3_36_47_01)
    (checkR3BucketSlice_sound c3_36_47_10)
    (checkR3BucketSlice_sound c3_36_47_11)

private theorem c3_49_60_00 : checkR3BucketSlice 49 60 1 5 false 1 5 false 0 16386 = true := by
  decide +kernel
private theorem c3_49_60_01 : checkR3BucketSlice 49 60 1 5 false 6 6 true 0 524290 = true := by
  decide +kernel
private theorem c3_49_60_10 : checkR3BucketSlice 49 60 6 6 true 1 5 false 0 524290 = true := by
  decide +kernel
private theorem c3_49_60_11 : checkR3BucketSlice 49 60 6 6 true 6 6 true 0 16777218 = true := by
  decide +kernel

theorem riseCap_3_49_60 : RiseCap.Valid 3 49 60 :=
  validBuckets3_to_valid (H := 6) (by decide)
    (checkR3BucketSlice_sound c3_49_60_00)
    (checkR3BucketSlice_sound c3_49_60_01)
    (checkR3BucketSlice_sound c3_49_60_10)
    (checkR3BucketSlice_sound c3_49_60_11)

theorem riseCap_3_47_60 : RiseCap.Valid 3 47 60 :=
  riseCap_mono_N_B riseCap_3_49_60 (by decide) (by decide)

private theorem c3_79_88_00 : checkR3BucketSlice 79 88 1 6 false 1 6 false 0 4098 = true := by
  decide +kernel
private theorem c3_79_88_01 : checkR3BucketSlice 79 88 1 6 false 7 7 true 0 262146 = true := by
  decide +kernel
private theorem c3_79_88_10 : checkR3BucketSlice 79 88 7 7 true 1 6 false 0 262146 = true := by
  decide +kernel
private theorem c3_79_88_11 : checkR3BucketSlice 79 88 7 7 true 7 7 true 0 16777218 = true := by
  decide +kernel

theorem riseCap_3_79_88 : RiseCap.Valid 3 79 88 :=
  validBuckets3_to_valid (H := 7) (by decide)
    (checkR3BucketSlice_sound c3_79_88_00)
    (checkR3BucketSlice_sound c3_79_88_01)
    (checkR3BucketSlice_sound c3_79_88_10)
    (checkR3BucketSlice_sound c3_79_88_11)

private theorem c3_86_95_00 : checkR3BucketSlice 86 95 1 6 false 1 6 false 0 4098 = true := by
  decide +kernel
private theorem c3_86_95_01 : checkR3BucketSlice 86 95 1 6 false 7 7 true 0 262146 = true := by
  decide +kernel
private theorem c3_86_95_10 : checkR3BucketSlice 86 95 7 7 true 1 6 false 0 262146 = true := by
  decide +kernel
private theorem c3_86_95_11 : checkR3BucketSlice 86 95 7 7 true 7 7 true 0 16777218 = true := by
  decide +kernel

theorem riseCap_3_86_95 : RiseCap.Valid 3 86 95 :=
  validBuckets3_to_valid (H := 7) (by decide)
    (checkR3BucketSlice_sound c3_86_95_00)
    (checkR3BucketSlice_sound c3_86_95_01)
    (checkR3BucketSlice_sound c3_86_95_10)
    (checkR3BucketSlice_sound c3_86_95_11)

theorem riseCap_3_82_95 : RiseCap.Valid 3 82 95 :=
  riseCap_mono_N_B riseCap_3_86_95 (by decide) (by decide)

private theorem c3_122_135_00 : checkR3BucketSlice 122 135 1 6 false 1 6 false 0 65538 = true := by
  decide +kernel
private theorem c3_122_135_01 : checkR3BucketSlice 122 135 1 6 false 7 7 true 0 4194306 = true := by
  decide +kernel
private theorem c3_122_135_10 : checkR3BucketSlice 122 135 7 7 true 1 6 false 0 4194306 = true := by
  decide +kernel
private theorem c3_122_135_11a : checkR3BucketSlice 122 135 7 7 true 7 7 true 0 67108864 = true := by
  decide +kernel
private theorem c3_122_135_11b : checkR3BucketSlice 122 135 7 7 true 7 7 true 67108864 134217728 = true := by
  decide +kernel
private theorem c3_122_135_11c : checkR3BucketSlice 122 135 7 7 true 7 7 true 134217728 201326592 = true := by
  decide +kernel
private theorem c3_122_135_11d : checkR3BucketSlice 122 135 7 7 true 7 7 true 201326592 268435458 = true := by
  decide +kernel

theorem riseCap_3_122_135 : RiseCap.Valid 3 122 135 :=
  validBuckets3_to_valid (H := 7) (by decide)
    (checkR3BucketSlice_sound c3_122_135_00)
    (checkR3BucketSlice_sound c3_122_135_01)
    (checkR3BucketSlice_sound c3_122_135_10)
    (validBucketSlice3_join
      (validBucketSlice3_join
        (checkR3BucketSlice_sound c3_122_135_11a)
        (checkR3BucketSlice_sound c3_122_135_11b))
      (validBucketSlice3_join
        (checkR3BucketSlice_sound c3_122_135_11c)
        (checkR3BucketSlice_sound c3_122_135_11d)))

end Collatz.RiseCaps
