import Collatz.Escape.Winners

/-!
# A single summable bound for every date

A short-lived winner may merge with another winner much later. At scale j
separate the starts already defeated at date 23j from those still canonical.
The former occupied fewer than 3^(23j)/2 slots across all earlier rows.
The latter still have distinct images, so we can apply the band estimate.
-/

noncomputable section
namespace Collatz.Escape
open Finset
open scoped Classical

/-- x is the chosen representative of a destination inside row n. -/
def active (x n : ℕ) : Prop := 0 < x ∧ T₁^[n] x ∈ targets n ∧ canon x n

/-- A start chosen at least once, counted just once across all dates. -/
def ever (x : ℕ) : Prop := ∃ n, active x n

private theorem early (s : Finset ℕ) (k : ℕ)
    (hs : ∀ x ∈ s, ∃ n < k, active x n) : 2*s.card + 1 ≤ 3^k := by
  induction k generalizing s with
  | zero =>
    have e : s = ∅ := eq_empty_of_forall_notMem (fun x hx => by
      obtain ⟨n, h, _⟩ := hs x hx
      omega)
    simp [e]
  | succ k ih =>
    have h : (s.filter (fun x => active x k)).card ≤ (targets k).card := by
      apply card_le_card_of_injOn (T₁^[k])
      · exact fun _ hx => (mem_filter.mp hx).2.2.1
      · intro x hx y hy e
        have a := (mem_filter.mp hx).2
        have b := (mem_filter.mp hy).2
        exact unique_canon a.1 b.1 a.2.2 b.2.2 e
    have h' := ih (s.filter (fun x => ¬active x k)) (by
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨n,hn,ha⟩ := hs x h₁
      exact ⟨n, lt_of_le_of_ne (Nat.le_of_lt_succ hn) (by rintro rfl; contradiction),ha⟩)
    simp only [targets, Nat.card_Icc, Nat.add_sub_cancel] at h
    rw [← card_filter_add_card_filter_not (s := s) (fun x => active x k), pow_succ]
    omega

private theorem slice (s : Finset ℕ) (j : ℕ) (hs : ∀ x ∈ s, ever x)
    (lo : ∀ x ∈ s, 2^(38*j) ≤ x) (hi : ∀ x ∈ s, x < 2^(38*(j+1))) :
    ∑ x ∈ s, 1/(x:ℝ) ≤ (38 * 6 + 1/2) * (75/128:ℝ)^j := by
  rw [← sum_filter_add_sum_filter_not s (fun x => canon x (23*j)), add_mul]
  refine add_le_add ?_ ?_
  · rw [mul_assoc]
    simpa using band_group (s.filter fun x => canon x (23*j)) (38*j) j 38 (by omega)
      (fun x hx => lo x (mem_filter.mp hx).1)
      (fun x hx => by simpa only [Nat.mul_succ] using hi x (mem_filter.mp hx).1) (by
        intro x hx y hy e
        obtain ⟨_,ax⟩ := hs x (mem_filter.mp hx).1
        obtain ⟨_,ay⟩ := hs y (mem_filter.mp hy).1
        exact unique_canon ax.1 ay.1 (mem_filter.mp hx).2 (mem_filter.mp hy).2 e)
  · let t := s.filter fun x => ¬ canon x (23*j)
    have h : 2*t.card + 1 ≤ 3^(23*j) := early t _ (by
      intro x hx
      obtain ⟨n,ha⟩ := hs x (mem_filter.mp hx).1
      exact ⟨n,lt_of_not_ge fun h => (mem_filter.mp hx).2 (canon_anti h ha.2.2),ha⟩)
    have hr : (2:ℝ)*t.card ≤ (3:ℝ)^(23*j) := by
      exact_mod_cast (show 2*t.card ≤ 3^(23*j) by omega)
    calc
      _ ≤ ∑ _x ∈ t, 1/(2:ℝ)^(38*j) := by
        apply sum_le_sum
        intro x hx
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast lo x (mem_filter.mp hx).1)
      _ = (t.card:ℝ)/2^(38*j) := by rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1/2 * ((3:ℝ)^(23*j)/2^(38*j)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by
        rw [pow_mul, pow_mul, ← div_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by norm_num)

private theorem cover (s : Finset ℕ) (j m : ℕ)
    (hs : ∀ x ∈ s, ever x) (lo : ∀ x ∈ s, 2^(38*j) ≤ x)
    (stop : ∀ x ∈ s, x < 2^(38*(j+m))) :
    ∑ x ∈ s, 1/(x:ℝ) ≤ tailCost j := by
  induction m generalizing s j with
  | zero =>
    have e : s = ∅ := eq_empty_of_forall_notMem (fun x hx =>
      (Nat.not_lt_of_le (lo x hx)) (stop x hx))
    rw [e, sum_empty]
    unfold tailCost
    positivity
  | succ m ih =>
    rw [← sum_filter_add_sum_filter_not s (fun x => x < 2^(38*(j+1)))]
    refine le_trans (add_le_add
      (slice _ j (fun x hx => hs x (mem_filter.mp hx).1) (fun x hx => lo x (mem_filter.mp hx).1)
        (fun _ hx => (mem_filter.mp hx).2))
      (ih _ (j+1) (fun x hx => hs x (mem_filter.mp hx).1)
        (fun _ hx => Nat.le_of_not_lt (mem_filter.mp hx).2)
        (fun x hx => by rw [show j+1+m = j+m.succ by omega]; exact stop x (mem_filter.mp hx).1))) ?_
    unfold tailCost
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ (75/128:ℝ)^j by positivity]

/-- The previous single-row tail bound holds for the union over all dates. -/
theorem lifetime_tail (s : Finset ℕ) (j : ℕ)
    (hs : ∀ x ∈ s, ever x) (lo : ∀ x ∈ s, 2^(38*j) ≤ x) :
    ∑ x ∈ s, 1/(x:ℝ) ≤ tailCost j := by
  let m := s.sup id + 1
  apply cover s j m hs lo
  intro x hx
  have h : x ≤ s.sup id := le_sup (f := id) hx
  exact (Nat.lt_two_pow_self (n := x)).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold m; omega))

/-- A single majorant on starting values, independent of the date. -/
def envelope (x : ℕ) : ℝ := if ever x then 1/(x:ℝ) else 0

theorem envelope_nonneg (x : ℕ) : 0 ≤ envelope x := by
  unfold envelope
  split <;> positivity

theorem envelope_summable : Summable envelope := by
  apply summable_of_sum_le envelope_nonneg (c := tailCost 0)
  intro s
  unfold envelope
  rw [← sum_filter]
  apply lifetime_tail _ 0 (fun _ hx => (mem_filter.mp hx).2)
  intro x hx
  obtain ⟨n,ha⟩ := (mem_filter.mp hx).2
  simpa using (show 1 ≤ x from ha.1)

end Collatz.Escape
