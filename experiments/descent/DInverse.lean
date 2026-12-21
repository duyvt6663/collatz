import DLeast

/-! Test a backward odd run followed by any number of halvings. All comparisons
    are about the same least starting value in one given component. -/
namespace Descent
open Collatz Cycles

private theorem up (a u : ℕ) (hu : 0 < u) :
    T₁^[a] (2^a*u-1)+1 = 3^a*u := by
  induction a generalizing u with
  | zero => simp; omega
  | succ a ih =>
    have hpos : 0 < 2^a*u := by positivity
    have step : T₁ (2^(a+1)*u-1) = 2^a*(3*u)-1 := by
      rw [pow_succ', Nat.mul_assoc, T₁, if_neg (by omega), Nat.mul_left_comm (2^a) 3 u]
      omega
    rw [Function.iterate_succ_apply, step, ih (3*u) (by omega), pow_succ, Nat.mul_assoc]

private theorem down (b z : ℕ) : T₁^[b] (2^b*z) = z := by
  induction b with
  | zero => simp
  | succ b ih =>
    have he : T₁ (2^(b+1)*z) = 2^b*z := by
      rw [pow_succ', Nat.mul_assoc, T₁,if_pos (by omega)]
      omega
    rw [Function.iterate_succ_apply,he,ih]

theorem inverse_path {z a b u : ℕ} (eq : 2^b*z+1 = 3^a*u) :
    T₁^[b+a] (2^a*u-1) = z := by
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at eq; omega)
  have e := up a u hu
  rw [← eq] at e
  rw [Function.iterate_add_apply, Nat.add_right_cancel e, down]

def BlockSafe (m z : ℕ) : Prop :=
  ∀ a b u : ℕ, 2^b*z+1 = 3^a*u → (2^a*u-1)%3 ≠ 0 → m+1 ≤ 2^a*u

theorem Least.safe {m : ℕ} (h : Least m) (i : ℕ) : BlockSafe m (T₁^[i] m) := by
  intro a b u eq unit
  have := h.least _ unit ⟨b+a,i,inverse_path eq⟩
  have := h.pos
  omega

/-- For each target the infinite inverse condition is a finite calculation. -/
def SafeTest (m z : ℕ) : Prop :=
  ∀ a : Fin (Nat.log2 m+1), ∀ b : Fin a.val,
    let u := (2^b.val*z+1)/3^a.val
    2^b.val*z+1 = 3^a.val*u → (2^a.val*u-1)%3 ≠ 0 → m+1 ≤ 2^a.val*u

instance (m z : ℕ) : Decidable (SafeTest m z) := by
  unfold SafeTest
  infer_instance

theorem test_iff {m z : ℕ} (hz : m ≤ z) :
    SafeTest m z ↔ BlockSafe m z := by
  constructor
  · intro test a b u eq unit
    have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at eq; omega)
    by_contra! bad
    have ha : 2^a ≤ m := (Nat.le_mul_of_pos_right (2^a) hu).trans (by omega)
    have hlog : a < Nat.log2 m+1 := by
      have h : m < 2^(Nat.log2 m+1) := Nat.lt_log2_self
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (ha.trans_lt h)
    have hb : b < a := by
      by_contra! h
      have hbad : 2^a*z+1 ≤ 2^b*z+1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h)) _
      have h₁ : 3^a*u ≤ 2^a*z := by
        calc
          _ ≤ (2*2)^a*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
          _ = 2^a*(2^a*u) := by rw [Nat.mul_pow,Nat.mul_assoc]
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    have ht := test ⟨a,hlog⟩ ⟨b,hb⟩
    dsimp only at ht
    have hu' : (2^b*z+1)/3^a = u := by rw [eq,Nat.mul_div_cancel_left _ (by positivity)]
    rw [hu'] at ht
    exact (not_le_of_gt bad) (ht eq unit)
  · intro h a b
    exact h _ _ _

/-- The first two inverse comparisons already remove whole residue classes. -/
theorem Least.residues {m : ℕ} (h : Least m) :
    (m%3 = 2 → m%9 = 5) ∧ (m%9 = 4 → m%27 = 4) ∧ m%9 ≠ 8 := by
  have lb := h.eligible.1
  have s : BlockSafe m m := h.safe 0
  have first : m%3 = 2 → m%9 = 5 := by
    intro hu
    by_contra he
    have := s 1 0 ((m+1)/3) (by norm_num; omega) (by norm_num; omega)
    norm_num at this
    omega
  refine ⟨first,?_,by omega⟩
  intro hu
  by_contra he
  have := s 2 1 ((2*m+1)/9) (by norm_num; omega) (by norm_num; omega)
  norm_num at this
  omega

end Descent
