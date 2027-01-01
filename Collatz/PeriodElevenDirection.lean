import Collatz.PeriodEleven

/-!
# Successive applications of the affine map x ↦ 9x - 1

Deterministic parts of the common destination and last-change arguments.
The population estimates are given in the companion paper.
-/

namespace Collatz.PeriodEleven.Direction
open Collatz.Cycles Finset

/-- The j-th input on base v. -/
def start (v : ℕ) : ℕ → ℕ
  | 0 => 3*v+2
  | j+1 => 9*start v j - 1

theorem shift (v j : ℕ) : start v (j+1) = start (9*v+5) j := by
  induction j with
  | zero => simp [start]; omega
  | succ j ih => simp only [start, show 9 * start v j - 1 = start (9*v+5) j from ih]

theorem centered (v j : ℕ) : 8*start v j = 3^(2*j+1)*(8*v+5)+1 := by
  induction j with
  | zero => simp [start]; omega
  | succ j ih =>
    have h : 0 < 3^(2*j+1) * (8*v+5) := by positivity
    rw [start, show 2*(j+1)+1 = 2*j+1+2 by omega, pow_add]
    rw [show 3^(2*j+1)*3^2*(8*v+5) = 9*(3^(2*j+1)*(8*v+5)) by ring]
    omega

theorem slope (v j h : ℕ) :
    start (v+h) j = start v j + 3^(2*j+1)*h := by
  have a := centered (v+h) j
  have b := centered v j
  nlinarith

/-- A path carries its initial index and its actual input.
The second coordinate can include an integer displacement. -/
def rank (z : ℕ × ℕ) (t : ℕ) := 2*z.1+1+oddCount z.2 t

def tag (z : ℕ × ℕ) (t : ℕ) := (rank z t, T₁^[t] z.2)

/-- An initially higher rank must tie before going below the other one. -/
theorem tie {a b : ℕ × ℕ} (init : b.1 < a.1) (s : ℕ)
    (cross : rank a s ≤ rank b s) : ∃ t ≤ s, rank a t = rank b t := by
  induction s with
  | zero =>
    simp [rank, oddCount] at cross
    omega
  | succ s ih =>
    by_cases prev : rank a s ≤ rank b s
    · obtain ⟨t, ht, he⟩ := ih prev
      exact ⟨t, by omega, he⟩
    refine ⟨s+1, le_rfl, ?_⟩
    unfold rank at prev cross ⊢
    rw [oddCount_succ, oddCount_succ] at cross ⊢
    omega

/-- A later path must take the higher anchor's destination if
rank ties with that anchor always close and there is a single cut. -/
theorem common_side {z high : ℕ × ℕ} {s n cut : ℕ}
    (init : high.1 < z.1) (upper : cut < rank high s)
    (same : cut < rank z s → tag z n = tag high n)
    (no_tie : ∀ t ≤ s, rank z t = rank high t → tag z n = tag high n) :
    tag z n = tag high n := by
  by_cases h : cut < rank z s
  · exact same h
  obtain ⟨t, ht, he⟩ := tie init s (by omega)
  exact no_tie t ht he

/-- The adjusted counts specify the unadjusted gap at an actual meeting. -/
theorem gap {z : ℕ × ℕ} {v n : ℕ} (h : tag z n = tag (1, v) n) :
    oddCount z.2 n + 2*z.1 = oddCount v n + 2 ∧ T₁^[n] z.2 = T₁^[n] v := by
  simp [tag, rank] at h
  exact ⟨by omega, h.2⟩

/-- Every separating word can be charged to a suffix with exactly one change. -/
theorem last_true (f : ℕ → Bool) {b : ℕ} (left : f 0 = true) (right : f b = false) :
    ∃ i < b, f i = true ∧ ∀ j, i < j → j ≤ b → f j = false := by
  let S := (range (b+1)).filter (fun i => f i = true)
  have h : S.Nonempty := ⟨0, by simp [S, left]⟩
  let i := S.max' h
  have hi : i ∈ S := max'_mem _ h
  simp only [S, mem_filter, mem_range] at hi
  have hn : i ≠ b := by
    intro he
    have := hi.2
    rw [he, right] at this
    contradiction
  refine ⟨i, by omega, hi.2, ?_⟩
  intro j hij hj
  cases he : f j with
  | false => rfl
  | true =>
    have mem : j ∈ S := by simp [S, he, show j < b+1 by omega]
    exact False.elim ((not_le.mpr hij) (le_max' S j mem))

/-- A weight averaged over all suffix lengths is at least two per step. -/
theorem suffix_budget (w : ℕ → ℝ) (b : ℕ)
    (lower : (2:ℝ)*b ≤ ∑ k ∈ range b, w k)
    (K : ℕ) (top last : ℝ)
    (short : ∀ i < K, w i ≤ top)
    (long : ∀ i ≥ K, w i ≤ last)
    (nonneg : 0 ≤ last) (positive : 0 ≤ top) :
    (2:ℝ)*b ≤ K*top + b*last := by
  have shift : ∀ i < K, w i ≤ top + last := by
    intro i hi
    linarith [short i hi]
  have split : ∀ i, w i ≤ (if i < K then top else 0) + last := by
    intro i
    split
    · exact shift i ‹_›
    · rw [zero_add]
      exact long i (by omega)
  apply lower.trans
  refine (sum_le_sum (s := range b) (fun i _ => split i)).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul, card_range]
  have sub : ((range b).filter (fun i => i < K)) ⊆ range K := by
    intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  have h := card_le_card sub
  rw [card_range] at h
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) positive) _


/-- A nonnegative decreasing sequence with the endpoint budgets cannot
drop below two at any fixed suffix length. -/
theorem suffix_floor (w : ℕ → ℝ) (mono : Antitone w) (pos : ∀ i, 0 ≤ w i)
    (lower : ∀ b : ℕ, (2:ℝ)*b ≤ ∑ k ∈ range b, w k) (K : ℕ) : 2 ≤ w K := by
  by_contra! small
  have hp : 0 < 2 - w K := by linarith
  obtain ⟨b, hb⟩ := exists_nat_gt ((K:ℝ) * w 0 / (2 - w K))
  have high := (div_lt_iff₀ hp).mp hb
  have bound := suffix_budget w b (lower b) K (w 0) (w K)
    (fun i _ => mono (Nat.zero_le i)) (fun _ hi => mono hi) (pos K) (pos 0)
  nlinarith


/-- Complete binary lifts preserve the adjusted ranks and change the state
by the corresponding odd slope. -/
theorem lifted (v j h k : ℕ) :
    tag (j, start (v+2^k*h) j) k =
    (rank (j, start v j) k,
     T₁^[k] (start v j) + 3^(rank (j, start v j) k)*h) := by
  have step : start (v+2^k*h) j = start v j + 2^k*(3^(2*j+1)*h) := by
    rw [slope]; ring
  have counts : oddCount (start (v+2^k*h) j) k = oddCount (start v j) k := by
    rw [step]
    apply Collatz.Affine.oddCount_eq_of_modEq
    simp [Nat.ModEq]
  simp only [tag, rank, counts]
  rw [step, Collatz.Affine.iterate_add_two_pow_mul, pow_add]
  congr 1
  ring

/-- On one complete class, the first and third powers have already met. -/
theorem nonmonotone_class (h : ℕ) :
    tag (0, start (911+2^11*h) 0) 11 = (7, 974+3^7*h) ∧
    tag (1, start (911+2^11*h) 1) 11 = (8, 2921+3^8*h) ∧
    tag (2, start (911+2^11*h) 2) 11 = (7, 974+3^7*h) := by
  have a : rank (0, start 911 0) 11 = 7 ∧ T₁^[11] (start 911 0) = 974 := by decide +kernel
  have b : rank (1, start 911 1) 11 = 8 ∧ T₁^[11] (start 911 1) = 2921 := by decide +kernel
  have c : rank (2, start 911 2) 11 = 7 ∧ T₁^[11] (start 911 2) = 974 := by decide +kernel
  rw [lifted, lifted, lifted, a.1, a.2, b.1, b.2, c.1, c.2]
  exact ⟨rfl, rfl, rfl⟩

/-- On the two complementary lifts the gap moves by opposite unit steps
or stays fixed. This is twice the one-step gain in the mean absolute gap. -/
theorem increment (d : ℕ) (b : ℤ) (hb : b = 0 ∨ b = 1) :
    |(d : ℤ)+b| + |(d : ℤ)-b| = 2*(d : ℤ) + if d = 0 then 2*b else 0 := by
  simp only [abs_eq_max_neg]
  split <;> omega

/-- An integer lower certificate may drop any subset of the future gains. -/
theorem retain_increments (full kept hit sub : ℕ → ℕ)
    (init : kept 0 ≤ full 0)
    (a : ∀ t, full (t+1) = 2*(full t + hit t))
    (b : ∀ t, kept (t+1) = 2*(kept t + sub t))
    (incl : ∀ t, sub t ≤ hit t) (n : ℕ) : kept n ≤ full n := by
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [a, b]
    have := incl n
    omega

/-- The bounds on the two leading shares, conditional on the gap estimate. -/
theorem share_bounds {u : ℝ} (h : 503/100 < u) :
    3/10 < 1/2 - 1/u ∧ 1/2 + 1/u < 7/10 := by
  have pos : 0 < u := by linarith
  have inv : 1/u < 1/5 := (div_lt_iff₀ pos).mpr (by linarith)
  constructor <;> linarith

end Collatz.PeriodEleven.Direction
