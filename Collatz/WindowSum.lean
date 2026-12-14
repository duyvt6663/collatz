import Collatz.WindowCount

namespace Collatz.Cycles.Window
open Finset Real

/-! Window sums on an open path. -/
variable (G : Row)

lemma shift_le (N : ℕ) (hN : N ≤ G.den) (f : ℕ → ℕ) (j : ℕ) (hj : j ≤ N) :
    (∑ i ∈ range (G.den-N), f (i+j)) ≤ ∑ i ∈ range G.den, f i := by
  have h : j + (G.den-N) ≤ G.den := by omega
  have he := sum_le_sum_of_subset (f := f) (range_mono h)
  rw [sum_range_add] at he
  simp_rw [add_comm j] at he
  omega

lemma edges (N : ℕ) (f : ℕ → ℕ) (u : ℕ) (hu : ∀ i, f i ≤ u) (j : ℕ) (hj : j ≤ N) :
    (∑ i ∈ range (G.den-N), f i) ≤ (∑ i ∈ range (G.den-N), f (i+j)) + N*u := by
  have he := sum_le_sum_of_subset (f := f) (range_mono (show G.den-N ≤ j+(G.den-N) by omega))
  rw [sum_range_add] at he
  simp_rw [add_comm j] at he
  have hh := sum_le_sum (s := range j) (g := fun _ => u) (fun i _ => hu i)
  rw [sum_const,smul_eq_mul,card_range] at hh
  have := Nat.mul_le_mul_right u hj
  omega

/-- Executable cell test, using an inclusive upper bound for the phases. -/
def fits (z w : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => decide (pos G z j + (w-z) ≤ G.den) && fits z w j

lemma fits_spec {z w n : ℕ} (h : fits G z w n = true) (i : ℕ) (hi : i < n) :
    pos G z i + (w-z) ≤ G.den := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le (show i ≤ n by omega) with rfl|hl
    · exact h.1
    exact ih h.2 hl

namespace Scheme

variable (C : Scheme) {B : ℕ} (A : Path C.grid B)
noncomputable def padded (i : ℕ) := if i+C.len < C.grid.den then C.paid A i C.len else C.top

lemma upper :
    (∑ i ∈ range C.grid.den, C.padded A i) ≤
    C.slots * (∑ i ∈ range C.grid.den, C.raw A i) + 2*C.len*C.top + (C.grid.den+C.len)*C.tip := by
  have hlen : C.len ≤ C.grid.den :=
    C.len_le.trans (by cases C.grid <;> decide)
  have hlast : C.last < C.len := Nat.lt_succ_self _
  let F := fun i => C.phi (A.h i)
  let pair := fun i => C.bonus (A.h i) (A.h (i+1)) (A.r i) (A.r (i+1))
  let R := range (C.grid.den-C.len)
  have e (i) (hi : i ∈ R) : C.padded A i + F (i+C.len) + pair (i+C.last) =
      (∑ j ∈ range C.len, C.raw A (i+j+1)) + F i + pair i + C.tip +
        (if C.whole then C.raw A i else 0) := by
    have h : i+C.len < C.grid.den := by have := mem_range.mp hi; omega
    have t := C.telescopes A i C.len h
    simp only [extra, sum_add_distrib, sum_ite_eq', mem_range, show 0 < C.len by omega,
      hlast, if_true, add_zero] at t
    have a : pair (i+C.last) ≤ C.tip := C.bonus_le _ _ _ _
    rw [padded,if_pos h]
    unfold F pair at *
    omega
  have hs := sum_congr (s₁ := R) rfl e
  simp only [sum_add_distrib] at hs
  have he := edges C.grid C.len F C.top (fun _ => min_le_left _ _) C.len le_rfl
  have hg := edges C.grid C.len pair C.tip (fun _ => C.bonus_le _ _ _ _) C.last hlast.le
  have hr : (∑ i ∈ R, ∑ j ∈ range C.len, C.raw A (i+j+1)) ≤
      C.len * ∑ i ∈ range C.grid.den, C.raw A i := by
    rw [sum_comm]
    have a := sum_le_sum (s := range C.len) (fun j hj =>
      shift_le C.grid C.len hlen (C.raw A) (j+1) (mem_range.mp hj))
    rw [sum_const,smul_eq_mul,card_range] at a
    simpa only [add_assoc] using a
  have tail : (∑ i ∈ range C.grid.den, C.padded A i) =
      (∑ i ∈ R, C.padded A i) + C.len*C.top := by
    rw [show C.grid.den = C.grid.den-C.len+C.len from (Nat.sub_add_cancel hlen).symm, sum_range_add]
    refine congrArg ((∑ i ∈ R, C.padded A i) + ·) ?_
    trans ∑ _ ∈ range C.len, C.top
    · apply sum_congr rfl
      intro i hi
      have ht := hlen
      rw [padded,if_neg (by omega)]
    rw [sum_const,smul_eq_mul,card_range]
  have hc : (∑ _ ∈ R, C.tip) ≤ C.grid.den*C.tip := by
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simp [R])
  have head : (∑ i ∈ R, C.raw A i) ≤ ∑ i ∈ range C.grid.den, C.raw A i :=
    sum_le_sum_of_subset (range_mono (Nat.sub_le _ _))
  rw [add_mul C.grid.den, mul_assoc 2]
  unfold R at *
  cases hw : C.whole <;> simp only [slots, hw, Bool.false_eq_true, if_true,
    if_false, sum_const_zero] at hs ⊢
  · omega
  · rw [Nat.succ_mul C.len]
    omega

def score (B z w t : ℕ) := (w-z)*(t+C.tip) - C.deficit B z w t

noncomputable def part (z w : ℕ) :=
  ∑ i ∈ range C.grid.den with z ≤ A.r i ∧ A.r i < w, C.padded A i

lemma score_le (hv : C.inputs B) (v : C.valid) (hb : 0 < B) {z w t : ℕ} (g : good C.grid C.len z w)
    (ht : t+C.tip ≤ C.top) : C.score B z w t ≤ C.part A z w := by
  let s := (range C.grid.den).filter fun i => z ≤ A.r i ∧ A.r i < w
  have card : s.card = w-z := by
    have e : s.image A.r = Ico z w := by
      ext a
      rw [mem_image, mem_Ico]
      constructor
      · rintro ⟨i,hi,rfl⟩; exact (mem_filter.mp hi).2
      intro ha
      have h : a ∈ (range C.grid.den).image A.r := by
        rw [A.perm]; exact mem_range.mpr (ha.2.trans_le g.2.1)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ⟨i,mem_filter.mpr ⟨hi,ha⟩,rfl⟩
    rw [← card_image_of_injOn (A.inj.mono (show ↑s ⊆ ↑(range C.grid.den) from
      fun i hi => (mem_filter.mp hi).1)), e, Nat.card_Ico]
  have bound := C.cell_bound A hv v hb g (s.filter fun i => i+C.len < C.grid.den)
    (fun i hi => ⟨(mem_filter.mp hi).2,(mem_filter.mp (mem_filter.mp hi).1).2⟩) t ht
  rw [sum_filter] at bound
  have ha (i) (_ : i ∈ s) : t+C.tip ≤ C.padded A i +
      (if i+C.len < C.grid.den then t+C.tip-C.paid A i C.len else 0) := by
    unfold padded
    split <;> omega
  have he := sum_le_sum ha
  rw [sum_const,smul_eq_mul,card,sum_add_distrib] at he
  unfold score part
  unfold s at *
  omega

/-- A row specifies the exclusive upper end and target before adding the
complementary pair charge. The preceding row supplies the lower end. -/
def check (B z : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (w,t)::cs =>
    if z < w && w ≤ C.grid.den && fits C.grid z w (C.len+1) && t+C.tip ≤ C.top then
      C.score B z w t + check B w cs
    else 0

lemma check_le (hv : C.inputs B) (v : C.valid) (hb : 0 < B) (z : ℕ) (cs : List (ℕ × ℕ)) :
    C.check B z cs ≤ C.part A z C.grid.den := by
  induction cs generalizing z with
  | nil => simp [check]
  | cons row cs ih =>
    rcases row with ⟨w,t⟩
    rw [check]
    split
    · rename_i h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨⟨hz,hw⟩,hf⟩,ht⟩ := h
      refine (Nat.add_le_add (C.score_le A hv v hb ⟨hz,hw,fun j hj => fits_spec C.grid hf j (by omega)⟩ ht)
        (ih w)).trans_eq ?_
      unfold part
      rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split_ifs <;> omega
    exact Nat.zero_le _

theorem lower (hv : C.inputs B) (v : C.valid) (hb : 0 < B) (cs : List (ℕ × ℕ)) :
    C.check B 0 cs ≤ C.slots * (∑ i ∈ range C.grid.den, C.raw A i) +
      2*C.len*C.top + (C.grid.den+C.len)*C.tip := by
  refine (C.check_le A hv v hb 0 cs).trans (le_trans ?_ (C.upper A))
  exact sum_le_sum_of_subset (filter_subset _ _)

end Scheme
end Collatz.Cycles.Window
