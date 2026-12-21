import Relaunch.RankFloor

/-!
Last rational-score minimum, strict descent on every discarded suffix,
and retention of the first occurrence and odd count at an actual minimum.
-/
namespace Collatz.RestartStudy.MinimumRecord
open ShortReversal RankFloor

/-- Compare the scores e * odd i x - c * i without natural subtraction. -/
def LastCut (c e x n l : Nat) : Prop :=
  l ≤ n ∧
  (∀ i, i ≤ n → e*odd l x + c*i ≤ e*odd i x + c*l) ∧
  ∀ i, l < i → i ≤ n → e*odd l x + c*i < e*odd i x + c*l

theorem last_exists (c e x n : Nat) : ∃ l, LastCut c e x n l := by
  induction n with
  | zero =>
    refine ⟨0, by decide, ?_, ?_⟩
    · intro i hi
      rw [show i = 0 by omega]
      exact Nat.le_refl _
    · intro i hi hi'
      omega
  | succ n ih =>
    obtain ⟨l, hl, low, late⟩ := ih
    by_cases h : e*odd (n+1) x + c*l ≤ e*odd l x + c*(n+1)
    · refine ⟨n+1, Nat.le_refl _, ?_, ?_⟩
      · intro i hi
        by_cases ha : i = n+1
        · rw [ha]
          exact Nat.le_refl _
        · have := low i (by omega)
          omega
      · intro i hi hi'
        omega
    · refine ⟨l, by omega, ?_, ?_⟩
      · intro i hi
        by_cases ha : i = n+1
        · rw [ha]
          omega
        exact low i (by omega)
      · intro i hli hi
        by_cases ha : i = n+1
        · rw [ha]
          omega
        exact late i hli (by omega)

theorem LastCut.suffix {c e x n l : Nat} (h : LastCut c e x n l)
    (i r : Nat) (endAt : i+r=l) : e*odd r (run i x) ≤ c*r := by
  have hl := h.1
  have a := h.2.1 i (by omega)
  rw [← endAt, odd_add, Nat.mul_add, Nat.mul_add] at a
  omega

theorem LastCut.following {c e x n l : Nat} (h : LastCut c e x n l)
    (r : Nat) (pos : 0 < r) (fits : l+r ≤ n) : c*r < e*odd r (run l x) := by
  have a := h.2.2 (l+r) (by omega) fits
  rw [odd_add, Nat.mul_add, Nat.mul_add] at a
  omega

private theorem step_bound (M x : Nat) :
    2*M^(x%2)*T x ≤ (3*M+1)^(x%2)*max M x := by
  have a := Nat.le_max_left M x
  have b := Nat.le_max_right M x
  by_cases h : x%2 = 0
  · simp [T,h]
    omega
  · have g : x%2=1 := by omega
    have stepEq : 2*T x = 3*x+1 := by rw [T, if_neg h]; omega
    have p := Nat.mul_le_mul_left (M*3) b
    rw [g, Nat.pow_one, Nat.pow_one, Nat.mul_comm 2, Nat.mul_assoc, stepEq,
      Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_comm 3]
    omega

/-- The first state can be smaller than M. All subsequent inputs are high. -/
theorem path_bound (M x n : Nat) (high : ∀ i, 0 < i → i ≤ n → M ≤ run i x) :
    2^n*M^(odd n x)*run n x ≤ (3*M+1)^(odd n x)*max M x := by
  induction n generalizing x with
  | zero => simpa [run,odd] using Nat.le_max_right M x
  | succ n ih =>
    have h := ih (T x) (fun i _ hi => high (i+1) (by omega) (by omega))
    have first : M ≤ T x := high 1 (by omega) (by omega)
    rw [Nat.max_eq_right first] at h
    rw [run,odd,Nat.pow_succ,Nat.pow_add,Nat.pow_add]
    calc
      _ = 2*M^(x%2)*(2^n*M^odd n (T x)*run n (T x)) := by ac_rfl
      _ ≤ 2*M^(x%2)*((3*M+1)^odd n (T x)*T x) := Nat.mul_le_mul_left _ h
      _ = (3*M+1)^odd n (T x)*(2*M^(x%2)*T x) := by ac_rfl
      _ ≤ (3*M+1)^odd n (T x)*((3*M+1)^(x%2)*max M x) :=
        Nat.mul_le_mul_left _ (step_bound M x)
      _ = _ := by rw [Nat.mul_assoc]

private theorem strict_power {M c e k l : Nat} (cpos : 0 < c)
    (gap : (3*M+1)^c < 2^e*M^c) (slope : e*k ≤ c*l) (lp : 0 < l) :
    (3*M+1)^k < 2^l*M^k := by
  by_cases hk : k=0
  · rw [hk, Nat.pow_zero, Nat.pow_zero, Nat.mul_one]
    exact Nat.one_lt_pow (by omega) (by decide)
  have raised := Nat.pow_lt_pow_left gap hk
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at raised
  have lim := Nat.mul_le_mul_right (M^(c*k)) (Nat.pow_le_pow_right (by decide : 0<2) slope)
  have h := Nat.lt_of_lt_of_le raised lim
  rw [Nat.mul_comm c k, Nat.mul_comm c l, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul,
      ← Nat.mul_pow] at h
  exact (Nat.pow_lt_pow_iff_left (by omega : c ≠ 0)).mp h

def SuffixBound (c e x l : Nat) : Prop :=
  ∀ i r, i+r=l → e*odd r (run i x) ≤ c*r

theorem above_cut {c e M x l : Nat} (mp : 0 < M) (cp : 0 < c)
    (gap : (3*M+1)^c < 2^e*M^c) (suf : SuffixBound c e x l)
    (high : M ≤ run l x) : ∀ i, i < l → run l x < run i x := by
  induction l generalizing x with
  | zero => intro i h; omega
  | succ l ih =>
    have s : SuffixBound c e (T x) l := by
      intro i r h
      exact suf (i+1) r (by omega)
    have prior := ih s high
    intro i hi
    cases i with
    | succ i => exact prior i (by omega)
    | zero =>
      have hpath : ∀ i, 0 < i → i ≤ l+1 → M ≤ run i x := by
        intro i hp hl
        cases i with
        | zero => omega
        | succ i =>
          by_cases eq : i=l
          · rw [eq]
            exact high
          exact Nat.le_trans high (Nat.le_of_lt (prior i (by omega)))
      have s0 : e*odd (l+1) x ≤ c*(l+1) := suf 0 (l+1) (by omega)
      have h := path_bound M x (l+1) hpath
      have power := strict_power cp gap s0 (by omega)
      have lt := Nat.mul_lt_mul_of_pos_right power (Nat.lt_of_lt_of_le mp high)
      have less := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le lt h)
      rw [run] at high less
      rw [run,run]
      omega

/-- x is the minimum through N, first attained at d with k odd departures. -/
structure Record (v N x d k : Nat) : Prop where
  within : d ≤ N
  value : run d v = x
  count : odd d v = k
  first : ∀ i, i < d → x < run i v
  least : ∀ i, i ≤ N → x ≤ run i v

theorem Record.tail {v N x d k l : Nat} (rec : Record v N x d k) (h : l ≤ d) :
    Record (run l v) (N-l) x (d-l) (k-odd l v) ∧
    d = l + (d-l) ∧ k = odd l v + (k-odd l v) := by
  have eq := run_add l (d-l) v
  have co := odd_add l (d-l) v
  have sum : l + (d-l) = d := by omega
  rw [sum, rec.value] at eq
  rw [sum, rec.count] at co
  have hN := rec.within
  refine ⟨⟨by omega, eq.symm, by omega, ?_, ?_⟩, sum.symm, by omega⟩
  · intro i hi
    rw [← run_add]
    exact rec.first _ (by omega)
  · intro i hi
    rw [← run_add]
    exact rec.least _ (by omega)

/-- A cut from date j can be made even if j is the true first minimum date. -/
theorem retain_record {v N x d k j n l c e M : Nat} (rec : Record v N x d k)
    (before : j ≤ d) (budget : j+n ≤ N) (mp : 0<M) (cp : 0<c)
    (gap : (3*M+1)^c < 2^e*M^c) (cut : LastCut c e (run j v) n l)
    (high : M ≤ run l (run j v)) :
    j+l ≤ d ∧ Record (run l (run j v)) (N-(j+l)) x (d-(j+l)) (k-odd (j+l) v) ∧
      d = j+l + (d-(j+l)) ∧
      k = odd j v + odd l (run j v) + (k-odd (j+l) v) := by
  have earlier := above_cut mp cp gap cut.suffix high
  have hl := cut.1
  have endLe : j+l ≤ d := by
    apply Nat.le_of_not_lt
    intro h
    have low := rec.least (j+l) (by omega)
    have bound := earlier (d-j) (by omega)
    rw [← run_add, ← run_add, show j+(d-j)=d by omega, rec.value] at bound
    omega
  have result := rec.tail endLe
  rw [run_add] at result
  exact ⟨endLe, result.1, result.2.1, by rw [← odd_add]; exact result.2.2⟩

set_option exponentiation.threshold 10000 in
/-- Numerical gap for the original site slope. -/
theorem site_gap : (3*65536+1)^6309 < 2^10000*65536^6309 := by decide

set_option exponentiation.threshold 100000 in
/-- Numerical gap for the fixed interior slope in the elementary mass bound. -/
theorem inner_gap : (3*65536+1)^63091 < 2^100000*65536^63091 := by decide

end Collatz.RestartStudy.MinimumRecord
