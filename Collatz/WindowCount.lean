import Collatz.WindowCapacity

/-!
Count the shortfall below a chosen price for each cell. At a transition
we subtract the increase in a bounded height potential. At the first and
last transition we add complementary charges for the same two-bit pattern.
The nonnegative prices let the recursion stop at a zero remaining budget.
-/
namespace Collatz.Cycles.Window
open Finset

structure Scheme where
  S : ℕ
  tip : ℕ
  top : ℕ
  cut : ℕ

def sigma (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sigma f n + f n

lemma sigma_eq (f : ℕ → ℕ) (n : ℕ) : sigma f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sigma]
  | succ n ih => rw [sigma, ih, sum_range_succ]

namespace Scheme
variable (C : Scheme)

def base (H : ℕ) := C.S * (2^H - 1) / (2 * 2^H)
def phi (h : ℕ) := min C.top (sigma (fun i => C.base (i+1)) h)
def bonus (h H : ℕ) := if 0 < h ∧ H = 0 then C.tip else 0
def extra (j h H : ℕ) :=
  (if j = 0 then C.bonus h H else 0) + (if j = 40 then C.tip - C.bonus h H else 0)

def fee (z w j h H : ℕ) :=
  price C.S (pos z (j+1) + (w-z)) H + C.phi h - C.phi H + C.extra j h H

def branches (z j h : ℕ) := h + turns z (j+1) - turns z j

/-- Remaining transitions, current height, remaining budget. Each terminal
branch uses the spacing bound, including the residue-3 restriction. -/
def walk (B z w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, h, b => b * cap B z w (turns z 41) h
  | k+1, h, b =>
    if b = 0 then 0 else
    let j := 40-k
    sigma (fun H => walk B z w k H (b - C.fee z w j h H)) (branches z j h)

def deficit (B z w t : ℕ) :=
  sigma (fun h => C.walk B z w 41 h (t+C.tip)) C.cut

def valid : Prop := C.phi C.cut = C.top ∧ C.top ≤ 41 * (C.S / 4)

variable {B z w : ℕ} (A : Path B)

noncomputable def raw (i : ℕ) := ⌊(C.S : ℝ) * loss (A.r i) (A.h i)⌋₊

lemma raw_ge {i r : ℕ} (hr : A.r i ≤ r) (hw : r ≤ Q) :
    price C.S r (A.h i) ≤ C.raw A i :=
  Nat.le_floor (price_le _ _ _ _ hr hw)

lemma base_price (r H : ℕ) : C.base H ≤ price C.S r H := by
  unfold price base
  apply (Nat.le_div_iff_mul_le (by unfold M; positivity)).mpr
  have h : M ≤ 2 * lo r := by
    have : M/2 ≤ lo r := le_max_left _ _
    exact (by decide : M ≤ 2 * (M/2)).trans (Nat.mul_le_mul_left _ this)
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right (2^H) h)).trans ?_
  have he := Nat.mul_le_mul_right (lo r) (Nat.div_mul_le_self (C.S*(2^H-1)) (2*2^H))
  calc
    _ = (C.S*(2^H-1)/(2*2^H)) * (2*2^H) * lo r := by ring
    _ ≤ _ := he.trans_eq (by ring)

lemma base_le (i : ℕ) (hi : i < Q) : C.base (A.h i) ≤ C.raw A i :=
  (C.base_price _ _).trans (C.raw_ge A (rlt A i hi).le le_rfl)

lemma phi_mono : Monotone C.phi := by
  apply monotone_nat_of_le_succ
  intro h
  unfold phi
  rw [sigma]
  omega

lemma increase (h H : ℕ) (he : H ≤ h + 1) : C.phi H ≤ C.base H + C.phi h := by
  rcases Nat.eq_or_lt_of_le he with rfl|hl
  · unfold phi
    rw [sigma]
    omega
  have := C.phi_mono (show H ≤ h by omega)
  omega

lemma base_pos {H : ℕ} (hh : 0 < H) : C.S / 4 ≤ C.base H := by
  have h : 2 ≤ 2^H := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  unfold base
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  calc
    _ ≤ C.S/4 * (4*(2^H-1)) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

noncomputable def paid (i n : ℕ) : ℕ := ∑ j ∈ range n,
  (C.raw A (i+j+1) + C.phi (A.h (i+j)) - C.phi (A.h (i+j+1)) +
    C.extra j (A.h (i+j)) (A.h (i+j+1)))

lemma rise (a : ℕ) (ha : a+1 < Q) : A.h (a+1) ≤ A.h a + 1 := by
  obtain ⟨t,ht,_,e⟩ := A.step a ha
  have h := rlt A a (by omega)
  unfold Q P at e
  unfold Q at h
  omega

lemma telescopes (i n : ℕ) (hi : i+n < Q) :
    C.paid A i n + C.phi (A.h (i+n)) =
    (∑ j ∈ range n, C.raw A (i+j+1)) + C.phi (A.h i) +
    (∑ j ∈ range n, C.extra j (A.h (i+j)) (A.h (i+j+1))) := by
  unfold paid
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (by omega)
    rw [← add_assoc] at hi ⊢
    have h := C.increase _ _ (rise A _ hi)
    have h' := C.base_le A _ hi
    rw [sum_range_succ, sum_range_succ (f := fun j => C.raw A (i+j+1)),
      sum_range_succ (f := fun j => C.extra j (A.h (i+j)) (A.h (i+j+1)))]
    omega

lemma saturated (v : C.valid) (i : ℕ) (hi : i+41 < Q) (hh : C.cut ≤ A.h i) :
    C.top ≤ C.paid A i 41 := by
  have aux (k : ℕ) (hk : k ≤ 41) :
      C.phi (A.h (i+k)) ≤ (∑ j ∈ range k, C.raw A (i+j+1)) ∨
      k * (C.S/4) ≤ ∑ j ∈ range k, C.raw A (i+j+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      specialize ih (by omega)
      have he : i+k+1 < Q := by omega
      have a := C.increase _ _ (rise A _ he)
      have b := C.base_le A _ he
      rw [← add_assoc, sum_range_succ, Nat.succ_mul]
      by_cases h : A.h (i+k+1) = 0
      · left; simp [h,phi,sigma]
      have := C.base_pos (Nat.pos_of_ne_zero h)
      omega
  have h := C.phi_mono hh
  rw [v.1] at h
  have ht : C.phi (A.h (i+41)) ≤ C.top := min_le_left _ _
  have htop := v.2
  have := C.telescopes A i 41 hi
  rcases aux 41 le_rfl with h|h <;> omega

lemma walk_bound (hb : 0 < B) (g : good z w) (s : Finset ℕ)
    (hs : ∀ i ∈ s, inside A z w i)
    (k j : ℕ) (hj : j+k = 41) (h b m : ℕ)
    (hh : ∀ i ∈ s, A.h (i+j) = h)
    (eq : ∀ i ∈ s, ∀ l ∈ s, ∀ t ≤ j, A.h (i+t) = A.h (l+t))
    (hp : ∀ i ∈ s, m ≤ b + C.paid A i j) :
    (∑ i ∈ s, (m - C.paid A i 41)) ≤ C.walk B z w k h b := by
  induction k generalizing s j h b with
  | zero =>
    have : j = 41 := by omega
    subst j
    rw [walk]
    refine (sum_le_sum (g := fun _ => b) fun i hi => Nat.sub_le_iff_le_add.mpr (hp i hi)).trans ?_
    rw [sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (capacity A hb g s hs eq h hh)
  | succ k ih =>
    rw [walk]
    split
    · rename_i hb'
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      have he : C.paid A i j ≤ C.paid A i 41 :=
        sum_le_sum_of_subset (range_mono (by omega))
      have := hp i hi
      omega
    simp only [show 40-k = j by omega, sigma_eq]
    let next := fun i => A.h (i+j+1)
    have hn (i) (hi : i ∈ s) : next i ∈ range (branches z j h) := by
      obtain ⟨a,ha,_,e⟩ := jump A g (hs i hi) j (by omega)
      rw [hh i hi] at e
      apply mem_range.mpr
      unfold next branches
      omega
    rw [← sum_fiberwise_of_maps_to hn]
    apply sum_le_sum
    intro H _
    apply ih _ (fun i hi => hs i (mem_filter.mp hi).1) (j+1) (by omega)
    · intro i hi
      rw [← add_assoc]
      exact (mem_filter.mp hi).2
    · intro i hi l hl t ht
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      obtain ⟨hl,el⟩ := mem_filter.mp hl
      rcases Nat.eq_or_lt_of_le ht with rfl|h'
      · rw [← add_assoc, ← add_assoc]; exact ei.trans el.symm
      exact eq i hi l hl _ (by omega)
    · intro i hi
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      unfold next at ei
      have hu := (hs i hi).2.2
      have hf := follow A g (hs i hi) (j+1) (by omega)
      rw [← add_assoc] at hf
      have he := C.raw_ge A (i := i+j+1) (r := pos z (j+1)+(w-z)) (by omega)
        (g.2.2 _ (by omega))
      have h' := hp i hi
      rw [ei] at he
      unfold paid at h' ⊢
      rw [sum_range_succ, ei, hh i hi]
      unfold fee
      omega

lemma cell_bound (v : C.valid) (hb : 0 < B) (g : good z w) (s : Finset ℕ)
    (hs : ∀ i ∈ s, inside A z w i) (t : ℕ) (ht : t+C.tip ≤ C.top) :
    (∑ i ∈ s, (t+C.tip - C.paid A i 41)) ≤ C.deficit B z w t := by
  let u := s.filter fun i => A.h i < C.cut
  have he : (∑ i ∈ s, (t+C.tip - C.paid A i 41)) =
      ∑ i ∈ u, (t+C.tip - C.paid A i 41) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hu
    exact Nat.sub_eq_zero_of_le (ht.trans (C.saturated A v i (hs i hi).1
      (le_of_not_gt fun h => hu (mem_filter.mpr ⟨hi,h⟩))))
  rw [he,deficit,sigma_eq,← sum_fiberwise_of_maps_to
    (show ∀ i ∈ u, A.h i ∈ range C.cut from fun _ hi => mem_range.mpr (mem_filter.mp hi).2)]
  apply sum_le_sum
  intro h _
  apply C.walk_bound A hb g _ (fun i hi => hs i (mem_filter.mp (mem_filter.mp hi).1).1) 41 0 rfl
  · exact fun _ hi => (mem_filter.mp hi).2
  · intro i hi l hl a ha
    have : a = 0 := by omega
    subst a
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
  · intros; omega

end Scheme
end Collatz.Cycles.Window
