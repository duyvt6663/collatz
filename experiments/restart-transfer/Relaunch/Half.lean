import Relaunch.Budget

/-! Moving by pure multiplication. Each input colour allows five
    closed intervals per period of 24, of total length 12. -/
namespace Collatz.RestartStudy
namespace Half

def Near (z : ℝ) (x : ℕ) := |5*z+5-5*(x:ℝ)| ≤ 6
def Inside (z : ℝ) (x : ℕ) := |5*z+5-5*(x:ℝ)| < 6

def Colour (odd : Bool) (x : ℕ) := if odd then x%3=1 else x%3=0
def Row (odd : Bool) (x : ℕ) := if odd then x%2=1 else x%8=0
def Scale (odd : Bool) (z w : ℝ) := if odd then 2*w=3*z else 8*w=9*z

/-- The integer at each date is only a centre label. No integer
    recurrence is assumed. Colour at date zero is free. -/
structure Walk (z : ℕ → ℝ) (x : ℕ → ℕ) (w : ℕ → Bool) : Prop where
  high : 2 ≤ z 0
  close : ∀ i, Near (z i) (x i)
  label : ∀ i, Row (w i) (x i)
  fromPrev : ∀ i, Colour (w i) (x (i+1))
  step : ∀ i, Scale (w i) (z i) (z (i+1))

variable {z : ℕ → ℝ} {x : ℕ → ℕ} {w : ℕ → Bool}

theorem Row.allowed {a : Bool} {u : ℕ} (h : Row a u) : Allowed u := by
  unfold Row at h
  unfold Allowed
  split at h <;> tauto

/-- The only possible failure of exact recovery is contact at an endpoint. -/
theorem local_step {a : Bool} {u v : ℕ} {s t : ℝ}
    (l : Near s u) (r : Inside t v) (o : Row a u) (c : Colour a v)
    (e : Scale a s t) : nextU u=v := by
  have hl := abs_le.mp l
  have hr := abs_lt.mp r
  cases a <;> simp only [Row,Colour,Scale,Bool.false_eq_true,if_true,if_false] at o c e
  · have lo : 9*u < 8*v+24 := by
      have h : 9*(u:ℝ) < 8*(v:ℝ)+24 := by linarith
      exact_mod_cast h
    have hi : 8*v < 9*u+24 := by
      have h : 8*(v:ℝ) < 9*(u:ℝ)+24 := by linarith
      exact_mod_cast h
    rw [nextU,if_neg (by omega)]
    omega
  · have lo : 3*u < 2*v+7 := by
      have h : 3*(u:ℝ) < 2*(v:ℝ)+7 := by linarith
      exact_mod_cast h
    have hi : 2*v < 3*u+5 := by
      have h : 2*(v:ℝ) < 3*(u:ℝ)+5 := by linarith
      exact_mod_cast h
    rw [nextU,if_pos o]
    omega

theorem pullback {a : Bool} {u v : ℕ} {s t : ℝ}
    (o : Row a u) (e : Scale a s t) (eq : nextU u=v) (r : Inside t v) :
    Inside s u := by
  have hr := abs_lt.mp r
  apply abs_lt.mpr
  cases a <;> simp only [Row,Scale,Bool.false_eq_true,if_true,if_false] at o e
  · rw [nextU,if_neg (by omega)] at eq
    have a : 9*u=8*v := by omega
    have b : 9*(u:ℝ)=8*v := by exact_mod_cast a
    constructor <;> linarith
  · rw [nextU,if_pos o] at eq
    have a : 3*u=2*v+1 := by omega
    have b : 3*(u:ℝ)=2*v+1 := by exact_mod_cast a
    constructor <;> linarith

theorem Walk.high_at (h : Walk z x w) (i : ℕ) : 2 ≤ z i := by
  induction i with
  | zero => exact h.high
  | succ i ih =>
    have f := h.step i
    unfold Scale at f
    split at f <;> linarith

theorem Walk.label_high (h : Walk z x w) (i : ℕ) : 2 ≤ x i := by
  have a := h.high_at i
  have b := abs_le.mp (h.close i)
  have g : 1 < (x i:ℝ) := by linarith
  have : 1 < x i := by exact_mod_cast g
  omega

/-- Each additional row costs at least one factor of two. -/
theorem Walk.ratio (h : Walk z x w) (i n : ℕ) :
    ∃ u v : ℕ, Nat.Coprime 2 u ∧
      5*z (i+n)*((2:ℝ)^n*v) = 5*z i*u := by
  induction n with
  | zero => exact ⟨1,1,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨u,v,odd,e⟩ := ih
    have f := h.step (i+n)
    unfold Scale at f
    split at f
    · refine ⟨u*3,v,odd.mul_right (by decide),?_⟩
      push_cast
      rw [pow_succ,←mul_assoc (5*z i),←e]
      change 5*z (i+n+1)*_ = _
      linear_combination 5*(2:ℝ)^n*(v:ℝ)*f
    · refine ⟨u*9,v*4,odd.mul_right (by decide),?_⟩
      push_cast
      rw [pow_succ,←mul_assoc (5*z i),←e]
      change 5*z (i+n+1)*_ = _
      linear_combination 5*(2:ℝ)^n*(v:ℝ)*f

theorem Walk.spacing (h : Walk z x w) (i n a b : ℕ)
    (s : 5*z i=a) (t : 5*z (i+n)=b) : 2^n ∣ a := by
  obtain ⟨u,v,odd,e⟩ := h.ratio i n
  rw [s,t] at e
  have eq : b*(2^n*v)=a*u := by exact_mod_cast e
  apply (odd.pow_left n).dvd_of_dvd_mul_right
  rw [←eq]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem Walk.eventual (h : Walk z x w) : ∃ N, ∀ i≥N, Inside (z i) (x i) := by
  by_cases d : ∃ i a, 5*z i=(a:ℕ)
  · obtain ⟨i,a,e⟩ := d
    refine ⟨i+a,?_⟩
    intro j l
    have pos : 0<a := by
      have t := h.high_at i
      have : 0<(a:ℝ) := by linarith
      exact_mod_cast this
    have bnd := abs_le.mp (h.close j)
    apply abs_lt.mpr
    by_contra! fail
    obtain ⟨b,g⟩ : ∃ b : ℕ, 5*z j=b := by
      have u : 2≤x j := h.label_high _
      by_cases m : 5*z j+5-5*(x j:ℝ) = 6
      · exact ⟨5*x j+1,by push_cast;linarith⟩
      have t : 5*z j+5-5*(x j:ℝ) = -6 := by grind
      refine ⟨5*x j-11,?_⟩
      have q : 11 ≤ 5*x j := by
        have : (11:ℝ) ≤ 5*x j := by linarith [h.high_at j]
        exact_mod_cast this
      rw [Nat.cast_sub q]
      push_cast
      linarith
    have v := h.spacing i (j-i) a b e (by rwa [Nat.add_sub_of_le (by omega : i≤j)])
    have u := Nat.le_of_dvd pos v
    have : j-i < 2^(j-i) := Nat.lt_two_pow_self
    omega
  · refine ⟨0,fun i _ => ?_⟩
    have bnd := abs_le.mp (h.close i)
    apply abs_lt.mpr
    constructor
    · by_contra! f
      have q : 11 ≤ 5*x i := by
        have : (11:ℝ) ≤ 5*x i := by linarith [h.high_at i]
        exact_mod_cast this
      apply d
      refine ⟨i,5*x i-11,?_⟩
      rw [Nat.cast_sub q]
      push_cast
      linarith
    · by_contra! f
      exact d ⟨i,5*x i+1,by push_cast;linarith⟩

theorem Walk.interior (h : Walk z x w) (i : ℕ) : Inside (z i) (x i) := by
  obtain ⟨N,g⟩ := h.eventual
  suffices ∀ n : ℕ, ∀ j, N ≤ j+n → Inside (z j) (x j) from this N i (by omega)
  intro n
  induction n with
  | zero => exact g
  | succ n ih =>
    intro j l
    have b := ih (j+1) (by omega)
    exact pullback (h.label _) (h.step _) (local_step (h.close _) b (h.label _)
      (h.fromPrev _) (h.step _)) b

theorem Walk.survivor (h : Walk z x w) : Survives (x 0) := by
  intro i
  have a : nextU^[i] (x 0)=x i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih]
      exact local_step (h.close _) (h.interior _) (h.label _) (h.fromPrev _) (h.step _)
  rw [a]
  exact (h.label _).allowed

end Half
end Collatz.RestartStudy
