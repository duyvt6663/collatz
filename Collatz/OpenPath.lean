import Collatz.WindowCover

/-!
# Open-path descent from Astra's W85 cover (N109)

W86's integer search and the reported verification level are separate hypotheses.
We use the reciprocal sum and correction estimate from the window proofs, but
need neither periodicity nor distinct inputs. The Farey certificates are those
of `Collatz.Cycles`, including the kernel-checked logarithm bounds.

The plus sign gives the odd correction log(1 + 1/(3u)) in `log_iterate_T₁`.
For the minus rule a multiplier drop already forces descent, and the
verification hypothesis fails at 5 and 17.
-/

namespace Collatz.Cycles
open Finset Real Window

namespace W85

abbrev B : ℕ := 2075 * 2 ^ 60

/-- Every shortcut state and every positive start reaching it by any number
of shortcut steps is at least B. The two paths can meet away from x. -/
def High (x : ℕ) : Prop :=
  ∀ i : ℕ, B ≤ T₁^[i] x ∧ ∀ y j : ℕ, 0 < y → T₁^[j] y = T₁^[i] x → B ≤ y

end W85

/-- W85's variable segment cover. The witness k counts shortcut steps.
Only the odd inputs at times 0 through k−1 contribute to either sum. -/
def W85Cover : Prop :=
  ∀ x : ℕ, x % 2 = 1 → W85.High x →
    ∃ k : ℕ, 1 ≤ oddCount x k ∧ oddCount x k ≤ 220 ∧
      Window.total W85.B x k ≤ (5488 / 10000 : ℝ) * oddCount x k

namespace W85

/-- A finite sufficient test for W85Cover. W86 inspects at most 220 inputs
and follows predecessor chains of length at most 2(8 + 7 + ⋯ + 1) = 72.
Starts at or above B/θ pass with a single odd input. -/
theorem cover_of_finite
    (check : ∀ x : ℕ, x % 2 = 1 → B ≤ x → 5488 * x < 10000 * B →
      (∀ i < 220, B ≤ T₁^[i] x ∧
        ∀ y < B, 0 < y → ∀ j ≤ 72, T₁^[j] y ≠ T₁^[i] x) →
      ∃ k ≤ 220, 1 ≤ oddCount x k ∧ oddCount x k ≤ 220 ∧
        total B x k ≤ (5488 / 10000 : ℝ) * oddCount x k) :
    W85Cover := by
  intro x ho h
  have hx : B ≤ x := (h 0).1
  by_cases hs : 5488 * x < 10000 * B
  · obtain ⟨k, -, hk⟩ := check x ho hx hs fun i _ =>
      ⟨(h i).1, fun y hy hy0 j _ he => hy.not_ge ((h i).2 y j hy0 he)⟩
    exact ⟨k, hk⟩
  · have hp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hb : 10000 * (B : ℝ) ≤ 5488 * x := by exact_mod_cast le_of_not_gt hs
    refine ⟨1, ?_⟩
    simp [oddCount, total, ho]
    apply (div_le_iff₀ hp).2
    norm_num [B] at hb
    linarith only [hb]

/-- Pull nonconvergence forward through the ordinary steps of the shortcut. -/
lemma avoids {x : ℕ} (hx : ¬ ReachesOne x) (i : ℕ) : ¬ ReachesOne (T₁^[i] x) := by
  obtain ⟨j, _, hj⟩ := exists_iterate_T_eq_iterate_T₁ i x
  rintro ⟨k, hk⟩
  exact hx ⟨k + j, by rw [Function.iterate_add_apply, hj, hk]⟩

/-- A verified start still reaches one from every later state, even if the
meeting occurs after its first visit to one. -/
lemma high_of_verified (hV : VerifiedBelow B) {x : ℕ} (hx : 0 < x)
    (h : ¬ ReachesOne x) : High x := by
  intro i
  have hi := avoids h i
  constructor
  · exact le_of_not_gt fun lt => hi (hV _ (iterate_T₁_pos hx i) lt)
  intro y j hy he
  by_contra! lt
  obtain ⟨k, -, hk⟩ := exists_iterate_T_eq_iterate_T₁ j y
  apply hi
  rw [← he, ← hk]
  clear hk
  induction k with
  | zero => exact hV y hy lt
  | succ k ih => rw [Function.iterate_succ_apply']; exact reaches_next ih

lemma High.shift {x : ℕ} (h : High x) (k : ℕ) : High (T₁^[k] x) := by
  intro i
  rw [← Function.iterate_add_apply]
  exact h (i + k)

/-- The crude bound pays for the tail, including a path with no odd input. -/
lemma High.total_le {x : ℕ} (h : High x) (n : ℕ) : total B x n ≤ oddCount x n := by
  rw [total, oddCount, Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with ho
  · have hu : (B : ℝ) ≤ T₁^[i] x := by exact_mod_cast (h i).1
    have hp : (0 : ℝ) < B := by norm_num [B]
    rw [ho, Nat.cast_one]
    exact (div_le_one (hp.trans_le hu)).2 hu
  · exact Nat.cast_nonneg _

private lemma count_add (x k l : ℕ) :
    oddCount x (k + l) = oddCount x k + oddCount (T₁^[k] x) l := by
  unfold oddCount
  rw [sum_range_add]
  simp only [add_comm k, Function.iterate_add_apply]

private lemma total_add (x k l : ℕ) :
    total B x (k + l) = total B x k + total B (T₁^[k] x) l := by
  unfold total
  rw [sum_range_add]
  simp only [add_comm k, Function.iterate_add_apply]

/-- With more than 220 odds left, a covered segment must fit by monotonicity.
An initial even step can always be consumed for free. -/
private lemma piece (hC : W85Cover) {x n : ℕ} (h : High x) (hn : 220 < oddCount x n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ total B x k ≤ (5488 / 10000 : ℝ) * oddCount x k := by
  rcases Nat.mod_two_eq_zero_or_one x with he | ho
  · have hn' : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e, oddCount] at hn
    exact ⟨1, by decide, hn', by simp [total, oddCount, he]⟩
  obtain ⟨k, hk, hm, ht⟩ := hC x ho h
  refine ⟨k, Nat.pos_of_ne_zero fun e => by simp [e, oddCount] at hk, ?_, ht⟩
  exact le_of_not_gt fun hlt => (hn.not_ge ((monoCount x hlt.le).trans hm))

/-- W85's open-end estimate. Each split passes the same single tail allowance
to the remaining suffix. -/
theorem total_bound (hC : W85Cover) {x : ℕ} (h : High x) (n : ℕ) :
    total B x n ≤ (5488 / 10000 : ℝ) * oddCount x n + 220 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : oddCount x n ≤ 220
    · have ha : (oddCount x n : ℝ) ≤ 220 := by exact_mod_cast hn
      exact (h.total_le n).trans (ha.trans (le_add_of_nonneg_left (by positivity)))
    obtain ⟨k, hk, hkn, ht⟩ := piece hC h (by omega : 220 < oddCount x n)
    have rest := ih (n - k) (by omega) (h.shift k)
    rw [← Nat.add_sub_of_le hkn, total_add, count_add, Nat.cast_add, mul_add, add_assoc]
    exact add_le_add ht rest

/-- At a nondecreasing endpoint the log gap is bounded above by the
correction. Strict positivity here comes from the multiplier hypothesis. -/
private lemma gap_bounds {x n : ℕ} (hx : 0 < x) (ha : 3 ^ oddCount x n < 2 ^ n)
    (he : x ≤ T₁^[n] x) :
    0 < (n : ℝ) * log 2 - oddCount x n * log 3 ∧
      3 * (B : ℝ) * (n * log 2 - oddCount x n * log 3) ≤ total B x n := by
  have hp : (3 : ℝ) ^ oddCount x n < 2 ^ n := by exact_mod_cast ha
  have hl := log_lt_log (by positivity) hp
  rw [log_pow, log_pow] at hl
  refine ⟨sub_pos.mpr hl, le_trans ?_ (Packed.corr_le_total hx)⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hm := Real.log_le_log (by exact_mod_cast hx : (0 : ℝ) < x)
    (show (x : ℝ) ≤ T₁^[n] x by exact_mod_cast he)
  rw [log_iterate_T₁ hx] at hm
  linarith only [hm]

/-- The crude estimate alone isolates (P,Q). Using 2^71 < B makes
the upper inequality strict and also rules out zero odd inputs. -/
private lemma short_pair {n a : ℕ} (hn : n < 217976794617)
    (hp : 0 < (n : ℝ) * log 2 - a * log 3)
    (hb : 3 * (B : ℝ) * (n * log 2 - a * log 3) ≤ a) :
    n = 114208327604 ∧ a = 72057431991 := by
  have hlt : 3 * ((2 ^ 71 : ℕ) : ℝ) * (n * log 2 - a * log 3) < a :=
    (mul_lt_mul_of_pos_right (by norm_num [B]) hp).trans_le hb
  have ha : 0 < a := by
    have ha' : (0 : ℝ) < a := lt_trans (by positivity) hlt
    exact_mod_cast ha'
  rcases bracket_dichotomy (a := 103768467013) (b := 65470613321) (p := 114208327604)
      (q := 72057431991) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by exact_mod_cast certA_left) (by exact_mod_cast certA_gap)
      (by exact_mod_cast certA_far) ha hp hlt with ⟨t, ht, hL, hK, _⟩ | ⟨_, hL⟩
  · constructor <;> omega
  · omega

/-- W85's stated margin after paying the tail. Keep the shared log 2
in log 3 = log 2 + log (3/2) to avoid losing precision to rounding. -/
lemma margin :
    (5488 / 10000 : ℝ) * 72057431991 + 220 + 6188641 <
      3 * (B : ℝ) * (114208327604 * log 2 - 72057431991 * log 3) := by
  have hq : (5488 / 10000 : ℚ) * 72057431991 + 220 + 6188641 <
      3 * (2075 * 2 ^ 60) *
        ((114208327604 - 72057431991) * (logSum (1 / 2) 115 - (1 / 2) ^ 115) -
          72057431991 * (logSum (1 / 3) 70 + (1 / 3) ^ 70 / 2)) := by
    decide +kernel
  have hr := (Rat.cast_lt (K := ℝ)).mpr hq
  unfold B
  push_cast at hr ⊢
  linarith only [hr, (abs_le.mp (log_two_near 115)).1,
    (abs_le.mp (log_three_sub_log_two_near 70)).2]

end W85

/-- W85. Every multiplier drop in this open interval forces strict descent
on a positive orbit that never reaches one. The stated lower endpoint is
redundant for descent (a strict drop is impossible at zero). -/
theorem descent_before_P_add_R (hV : VerifiedBelow (2075 * 2 ^ 60)) (hC : W85Cover)
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x)
    (n : ℕ) (_hn1 : 1 ≤ n) (hn : n < 217976794617)
    (ha : 3 ^ oddCount x n < 2 ^ n) : T₁^[n] x < x := by
  by_contra! he
  have h := W85.high_of_verified hV hx0 hx
  obtain ⟨hp, hb⟩ := W85.gap_bounds hx0 ha he
  obtain ⟨hL, hK⟩ := W85.short_pair hn hp (hb.trans (h.total_le n))
  have hfin := hb.trans (W85.total_bound hC h n)
  rw [hK, hL] at hfin
  simp only [Nat.cast_ofNat] at hfin
  linarith only [W85.margin, hfin]

/-- At a least positive counterexample the multiplier stays strictly above
one for the entire interval. Minimality is expressed by verification below x. -/
theorem multiplier_gt_of_least (hV : VerifiedBelow (2075 * 2 ^ 60)) (hC : W85Cover)
    (x : ℕ) (hx0 : 0 < x) (hx : ¬ ReachesOne x) (hmin : VerifiedBelow x)
    (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 217976794617) :
    2 ^ n < 3 ^ oddCount x n := by
  rcases lt_trichotomy (2 ^ n) (3 ^ oddCount x n) with h | h | h
  · exact h
  · have he : Even (2 ^ n) := even_two.pow_of_ne_zero (by omega)
    have ho : Odd (3 ^ oddCount x n) := (show Odd (3 : ℕ) by decide).pow
    rw [h] at he
    exact absurd (Nat.odd_iff.mp ho) (by rw [Nat.even_iff.mp he]; decide)
  · have hd := descent_before_P_add_R hV hC x hx0 hx n hn1 hn h
    exact absurd (hmin _ (iterate_T₁_pos hx0 n) hd) (W85.avoids hx n)

end Collatz.Cycles
