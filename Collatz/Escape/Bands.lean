import Collatz.EscapeBlocks
import Collatz.Cycles

/-!
# Counting distinct shortcut images in a binary box

At date `23*j` a path with at most `14*j` odd inputs has a small image.
The remaining paths have few even inputs. Count them by assigning weight
`(2/3)^m` to a parity word with `m` even positions. Neither argument assumes
independence of steps in the actual set of starts.
-/

namespace Collatz.Escape
open Finset Cycles

private theorem affine_upper (x k : ℕ) :
    2^k * T₁^[k] x ≤ 3^(oddCount x k) * (x + 2^k) := by
  induction k with
  | zero => simp [oddCount]
  | succ k ih =>
    have h : 2 * T₁ (T₁^[k] x) ≤ 3^(T₁^[k] x % 2) * (T₁^[k] x + 1) := by
      rcases Nat.mod_two_eq_zero_or_one (T₁^[k] x) with e | e
      · rw [T₁_even e, e, pow_zero]
        omega
      · rw [T₁_odd e, e, pow_one]
        omega
    have hp : 2^k ≤ 3^(oddCount x k) * 2^k :=
      Nat.le_mul_of_pos_left _ (by positivity)
    rw [Function.iterate_succ_apply', pow_succ, oddCount_succ, pow_add]
    calc
      _ = 2^k * (2 * T₁ (T₁^[k] x)) := by rw [mul_assoc]
      _ ≤ 2^k * (3^(T₁^[k] x % 2) * (T₁^[k] x + 1)) :=
        Nat.mul_le_mul_left _ h
      _ = 3^(T₁^[k] x % 2) * (2^k * T₁^[k] x + 2^k) := by ring
      _ ≤ 3^(T₁^[k] x % 2) * (3^oddCount x k * (x + 2^k) + 3^oddCount x k * 2^k) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add ih hp)
      _ = _ := by ring

private theorem mark_count (x k : ℕ) :
    (marks x k).card + oddCount x k = k := by
  rw [marks, card_filter, oddCount, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range k, 1 := by
      apply sum_congr rfl
      intro i _
      split <;> omega
    _ = k := by simp

private theorem shift_parity (x a k i : ℕ) (hi : i < k) :
    T₁^[i] (x + 2^k * a) % 2 = T₁^[i] x % 2 := by
  induction k generalizing x a i with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    cases i with
    | zero => exact Nat.add_mul_mod_self_left _ _ _
    | succ i =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T₁, T₁,
        Nat.add_mul_mod_self_left]
      split
      · rw [Nat.add_mul_div_left _ _ (by decide)]
        exact ih (x/2) a i (by omega)
      · rw [show 3 * (x + 2 * (2^k * a)) + 1 = 3*x+1 + 2*(2^k*(3*a)) by ring,
          Nat.add_mul_div_left _ _ (by decide)]
        exact ih ((3*x+1)/2) (3*a) i (by omega)

private theorem marks_mod (x k : ℕ) : marks (x % 2^k) k = marks x k := by
  ext i
  by_cases hi : i < k
  · have h := shift_parity (x % 2^k) (x / 2^k) k i hi
    rw [Nat.mod_add_div] at h
    simp [marks, hi, h]
  · simp [marks, hi]

private theorem parity_weight (s : Finset ℕ) (d k : ℕ)
    (small : ∀ x ∈ s, x < d * 2^k) :
    ∑ x ∈ s, (2/3 : ℚ)^(marks x k).card ≤ d * (5/3 : ℚ)^k := by
  let word := fun x : ℕ => (x / 2^k, marks x k)
  have inj : Set.InjOn word ↑s := by
    intro x _ y _ e
    have he : x / 2^k = y / 2^k := congrArg Prod.fst e
    have hm : marks x k = marks y k := congrArg Prod.snd e
    have h : x % 2^k = y % 2^k := by
      apply marks_inj k _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
      rw [marks_mod, marks_mod, hm]
    exact (Nat.mod_add_div x (2^k)).symm.trans (by rw [he, h, Nat.mod_add_div])
  have sub : s.image word ⊆ range d ×ˢ (range k).powerset := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    refine mem_product.mpr ⟨mem_range.mpr ?_, mem_powerset.mpr (filter_subset _ _)⟩
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (small x hx)
  let r := (2/3 : ℚ)
  have hsum : ∑ v ∈ (range k).powerset, r^v.card = (5/3 : ℚ)^k := by
    have he : 1 + r = 5/3 := by norm_num [r]
    simpa only [prod_const, card_range, he] using
      (prod_one_add (f := fun _ : ℕ => r) (range k)).symm
  calc
    _ = ∑ v ∈ s.image word, r^v.2.card := (sum_image inj).symm
    _ ≤ ∑ v ∈ range d ×ˢ (range k).powerset, r^v.2.card :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold r; positivity)
    _ = _ := by simp only [sum_product, hsum, sum_const, card_range, nsmul_eq_mul]

private theorem many_odd (s : Finset ℕ) (j d : ℕ)
    (small : ∀ x ∈ s, x < d * 2^(23*j))
    (many : ∀ x ∈ s, 14*j < oddCount x (23*j)) :
    s.card ≤ d * 4915200^j := by
  have h : (s.card : ℚ) ≤ (d : ℚ) * 4915200^j := by
    apply le_of_mul_le_mul_right (a := (2/3 : ℚ)^(9*j)) _ (by positivity)
    calc
      _ = ∑ _x ∈ s, (2/3 : ℚ)^(9*j) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s, (2/3 : ℚ)^(marks x (23*j)).card := by
        apply sum_le_sum
        intro x hx
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        have := mark_count x (23*j)
        have := many x hx
        omega
      _ ≤ d * (5/3 : ℚ)^(23*j) := parity_weight s d _ small
      _ ≤ _ := by
        rw [pow_mul, pow_mul, mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity)
  exact_mod_cast h

private theorem few_odd (s : Finset ℕ) (j d : ℕ) (hd : 0 < d)
    (small : ∀ x ∈ s, x < d * 2^(23*j))
    (distinct : Set.InjOn (T₁^[23*j]) ↑s)
    (few : ∀ x ∈ s, oddCount x (23*j) ≤ 14*j) :
    s.card ≤ 2*d * 4782969^j := by
  rw [← card_range (2*d * 4782969^j)]
  refine card_le_card_of_injOn (T₁^[23*j]) ?_ distinct
  intro x hx
  apply mem_range.mpr
  have he : 3 ^ oddCount x (23*j) ≤ 4782969^j := by
    rw [show 4782969 = 3^14 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (few x hx)
  have hu : x + 2^(23*j) < 2*d * 2^(23*j) := by
    have h := small x hx
    have h' : 2^(23*j) ≤ d * 2^(23*j) := Nat.le_mul_of_pos_left _ hd
    rw [mul_assoc]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(23*j))
  calc
    _ ≤ 3^oddCount x (23*j) * (x + 2^(23*j)) := affine_upper x _
    _ ≤ 4782969^j * (x + 2^(23*j)) := Nat.mul_le_mul_right _ he
    _ < 4782969^j * (2*d * 2^(23*j)) := Nat.mul_lt_mul_of_pos_left hu (by positivity)
    _ = _ := by ring

/-- A date of `23*j` suffices to save a factor `(75/128)^j`, up to constants,
on the number of distinct images of a box of width `d * 2^(23*j)`. -/
theorem wide_card (s : Finset ℕ) (j d : ℕ)
    (small : ∀ x ∈ s, x < d * 2^(23*j))
    (distinct : Set.InjOn (T₁^[23*j]) ↑s) :
    s.card ≤ d * (3 * 4915200^j) := by
  by_cases hd : d = 0
  · have hempty : s = ∅ := eq_empty_of_forall_notMem (by
      intro x hx
      simpa [hd] using small x hx)
    simp [hempty]
  let p := fun x => oddCount x (23*j) ≤ 14*j
  rw [← card_filter_add_card_filter_not p]
  have hlow := few_odd (s.filter p) j d (Nat.pos_of_ne_zero hd)
    (fun x hx => small x (mem_filter.mp hx).1)
    (distinct.mono (fun _ hx => (mem_filter.mp hx).1))
    (fun _ hx => (mem_filter.mp hx).2)
  have hhigh := many_odd (s.filter fun x => ¬ p x) j d
    (fun x hx => small x (mem_filter.mp hx).1)
    (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
  calc
    _ ≤ 2*d * 4782969^j + d * 4915200^j := Nat.add_le_add hlow hhigh
    _ ≤ 2*d * 4915200^j + d * 4915200^j :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)) _
    _ = _ := by ring

end Collatz.Escape
