import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Ring
import Collatz.MCycles.Small

/-!
For the split 1/2, 1/3, 1/7, 1/43, the leftover fraction is 1/1806.
Every prime power above the remaining length forces a carry.
-/

namespace Hanson
open Nat Finset

theorem lcm_pos (n : ℕ) : 0 < initialLCM n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.lcm_pos ih (Nat.succ_pos n)

theorem mem_dvd {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) : k ∣ initialLCM n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [initialLCM]
    by_cases h : k = n+1
    · exact h ▸ Nat.dvd_lcm_right _ _
    exact dvd_trans (ih (by omega)) (Nat.dvd_lcm_left _ _)

theorem lcm_dvd {n z : ℕ} (h : ∀ k : ℕ, 0 < k → k ≤ n → k ∣ z) :
    initialLCM n ∣ z := by
  induction n with
  | zero => exact one_dvd _
  | succ n ih =>
    exact Nat.lcm_dvd (ih fun k hk hn => h k hk (by omega)) (h _ (by omega) (le_refl _))

theorem split_le (n : ℕ) : n/2 + n/3 + n/7 + n/43 ≤ n := by omega

def rest (n : ℕ) : ℕ := n - n/2 - n/3 - n/7 - n/43

theorem parts (n : ℕ) : n = n/2 + n/3 + n/7 + n/43 + rest n := by
  have := split_le n
  unfold rest
  omega

def choices (n a b c d : ℕ) : ℕ :=
  n.choose a * (n-a).choose b * (n-a-b).choose c * (n-a-b-c).choose d

theorem factor_eq {n a b c d m : ℕ} (h : n = a+b+c+d+m) :
    choices n a b c d * (a ! * b ! * c ! * d ! * m !) = n ! := by
  have hm : m = n-a-b-c-d := by omega
  unfold choices
  rw [hm]
  calc
    _ = n.choose a * a ! * ((n-a).choose b * b ! *
        ((n-a-b).choose c * c ! * ((n-a-b-c).choose d * d ! * (n-a-b-c-d)!))) := by ring
    _ = n ! := by
      rw [Nat.choose_mul_factorial_mul_factorial (n := n-a-b-c) (k := d) (by omega),
          Nat.choose_mul_factorial_mul_factorial (n := n-a-b) (k := c) (by omega),
          Nat.choose_mul_factorial_mul_factorial (n := n-a) (k := b) (by omega),
          Nat.choose_mul_factorial_mul_factorial (n := n) (k := a) (by omega)]

private theorem div_pair (a b : ℕ) {q : ℕ} (hq : 0 < q) :
    a/q + b/q ≤ (a+b)/q := by
  rw [Nat.le_div_iff_mul_le hq, add_mul, mul_comm _ q, mul_comm (b/q) q]
  exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)

private theorem swap (a b q : ℕ) : a/b/q = a/q/b := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm b q]

theorem carry {k n q : ℕ} (hk : 0 < k) (hn : k ≤ n) (hq : 0 < q) :
    n/2/q + n/3/q + n/7/q + n/43/q + rest n/q + (if q ∣ k then 1 else 0) ≤
    n/q + (if q ∣ initialLCM (rest n) then 1 else 0) := by
  have base : n/2/q + n/3/q + n/7/q + n/43/q + rest n/q ≤ n/q := by
    have h1 := div_pair (n/2) (n/3) hq
    have h2 := div_pair (n/2+n/3) (n/7) hq
    have h3 := div_pair (n/2+n/3+n/7) (n/43) hq
    have h4 := div_pair (n/2+n/3+n/7+n/43) (rest n) hq
    rw [← parts n] at h4
    omega
  by_cases h : q ∣ k
  · by_cases hm : q ≤ rest n
    · rw [if_pos h, if_pos (mem_dvd hq hm)]
      omega
    have hqn := (Nat.le_of_dvd hk h).trans hn
    have hpos : 1 ≤ n/q := (Nat.le_div_iff_mul_le hq).mpr (by simpa)
    rw [Nat.div_eq_of_lt (by omega : rest n < q), swap n 2 q, swap n 3 q,
      swap n 7 q, swap n 43 q, if_pos h]
    omega
  rw [if_neg h]
  omega

private theorem add_val (p : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x*y).factorization p = x.factorization p + y.factorization p := by
  rw [Nat.factorization_mul hx.ne' hy.ne']
  rfl

theorem recurrence (n : ℕ) :
    initialLCM n ∣ choices n (n/2) (n/3) (n/7) (n/43) * initialLCM (rest n) := by
  let P := choices n (n/2) (n/3) (n/7) (n/43)
  have fact := factor_eq (parts n)
  have pp : 0 < P := Nat.pos_of_ne_zero fun h =>
    (Nat.factorial_ne_zero n) (by rw [← fact]; exact mul_eq_zero_of_left h _)
  apply Hanson.lcm_dvd
  intro k hk hn
  rw [← Nat.factorization_le_iff_dvd hk.ne' (Nat.mul_pos pp (lcm_pos _)).ne']
  intro p
  by_cases hp : p.Prime
  · let B := max (Nat.log p n) (Nat.log p (initialLCM (rest n))) + 1
    have Bn : Nat.log p n < B := by unfold B; omega
    have Bi : Nat.log p (initialLCM (rest n)) < B := by unfold B; omega
    have series (a : ℕ) (ha : a ≤ n) :
        ∑ i ∈ Ico 1 B, a / p^i = (a !).factorization p :=
      (Nat.factorization_factorial hp ((Nat.log_mono_right ha).trans_lt Bn)).symm
    have divs (a : ℕ) (ha : 0 < a) (hb : Nat.log p a < B) :
        ∑ i ∈ Ico 1 B, (if p^i ∣ a then 1 else 0) = a.factorization p := by
      rw [Finset.sum_boole, Nat.cast_id]
      exact (Nat.factorization_eq_card_pow_dvd_of_lt hp ha
        (Nat.lt_pow_of_log_lt hp.one_lt hb)).symm
    have sums := Finset.sum_le_sum (s := Ico 1 B)
      (fun i _ => carry hk hn (pow_pos hp.pos i))
    simp only [Finset.sum_add_distrib] at sums
    rw [series _ (Nat.div_le_self n 2), series _ (Nat.div_le_self n 3),
      series _ (Nat.div_le_self n 7), series _ (Nat.div_le_self n 43),
      series (rest n) (by unfold rest; omega), series n (le_refl _),
      divs k hk ((Nat.log_mono_right hn).trans_lt Bn), divs _ (lcm_pos _) Bi] at sums
    rw [← fact, add_val p pp (by repeat' first | apply Nat.mul_pos | apply Nat.factorial_pos),
      add_val p (by repeat' first | apply Nat.mul_pos | apply Nat.factorial_pos) (Nat.factorial_pos _),
      add_val p (by repeat' first | apply Nat.mul_pos | apply Nat.factorial_pos) (Nat.factorial_pos _),
      add_val p (by repeat' first | apply Nat.mul_pos | apply Nat.factorial_pos) (Nat.factorial_pos _),
      add_val p (Nat.factorial_pos _) (Nat.factorial_pos _)] at sums
    rw [add_val p pp (lcm_pos _)]
    omega
  rw [Nat.factorization_eq_zero_of_not_prime k hp]
  exact Nat.zero_le _

end Hanson
