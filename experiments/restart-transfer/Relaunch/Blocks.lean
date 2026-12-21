import Relaunch.Anchor

/-! A finite path close to the rational fixed point of an A-run
    followed by B. No infinite trajectory is assumed. -/
namespace Collatz.RestartStudy.Packet

def Plays (n x y : ℕ) := Lasts n x ∧ nextU^[n] x=y

theorem Plays.append {i j x y z : ℕ} (a : Plays i x y) (b : Plays j y z) :
    Plays (i+j) x z := by
  rcases a with ⟨h,rfl⟩
  constructor
  · intro k l
    by_cases e : k < i
    · exact h _ e
    · have f := b.1 (k-i) (by omega)
      rwa [←Function.iterate_add_apply, Nat.sub_add_cancel (by omega : i≤k)] at f
  · rw [Nat.add_comm,Function.iterate_add_apply,b.2]

/-- Removing all available twos from a distance to one. -/
theorem play_odd {Q n x t : ℕ} (unit : Nat.Coprime 2 Q)
    (e : Q*x=Q+2^n*t) :
    ∃ y, Plays n x y ∧ Q*y=Q+3^n*t := by
  induction n generalizing x t with
  | zero => exact ⟨x,⟨by intro i l;omega,rfl⟩,e⟩
  | succ n ih =>
    have p : Q%2=1 := by
      obtain ⟨a,b⟩ := Nat.coprime_two_left.mp unit
      omega
    rw [pow_succ' 2,mul_assoc] at e
    have o : x%2=1 := by
      have r : Q*x%2=1 := by omega
      rw [Nat.mul_mod,p,one_mul,Nat.mod_mod] at r
      exact r
    have a : 2*nextU x+1=3*x := by rw [nextU,if_pos o];omega
    have f : Q*nextU x=Q+2^n*(3*t) := by
      have w := congrArg (fun u => Q*u) a
      rw [show Q*(2*nextU x+1)=2*(Q*nextU x)+Q by ring,
        show Q*(3*x)=3*(Q*x) by ring,e] at w
      rw [mul_left_comm (2^n) 3 t]
      omega
    obtain ⟨y,b,c⟩ := ih f
    refine ⟨y,⟨(lasts_succ n x).mpr ⟨Or.inl o,b.1⟩,?_⟩,?_⟩
    · rw [Function.iterate_succ_apply,b.2]
    · rw [c,pow_succ 3,mul_assoc]

/-- Q = 9g+2^h and g = 3^h-2^h. A full block consumes 8·2^h
    in the numerator of x - 9g/Q and supplies 9·3^h. -/
theorem play_block {Q g h x t : ℕ} (unit : Nat.Coprime 2 Q)
    (base : Q=9*g+2^h) (delta : 3^h=g+2^h) (p : 0<t)
    (e : Q*x=9*g+(8*2^h)*t) :
    ∃ y, Plays (h+1) x y ∧ Q*y=9*g+(9*3^h)*t := by
  have red : Q*x=Q+2^h*(8*t-1) := by
    rw [Nat.mul_sub, Nat.mul_one, mul_left_comm (2^h) 8 t]
    rw [mul_assoc] at e
    have u : 2^h ≤ 8*(2^h*t) := by
      have := Nat.mul_le_mul_left (2^h) (show 1≤t by omega)
      rw [mul_one] at this
      omega
    omega
  obtain ⟨v,a,b⟩ := play_odd unit red
  have f : Q*v=8*(g+3^h*t) := by
    rw [Nat.mul_sub,Nat.mul_one,mul_left_comm (3^h) 8 t] at b
    have := Nat.mul_le_mul_left (3^h) (show 1≤t by omega)
    rw [mul_one] at this
    omega
  have div : 8 ∣ v := (unit.pow_left 3).dvd_of_dvd_mul_left ⟨_,f⟩
  have u : v%8=0 := Nat.mod_eq_zero_of_dvd div
  have step : 8*nextU v=9*v := by rw [nextU,if_neg (by omega)];omega
  have ok : Plays 1 v (nextU v) := by
    exact ⟨(lasts_succ 0 v).mpr ⟨Or.inr u,by intro i l;omega⟩,rfl⟩
  refine ⟨_,a.append ok,?_⟩
  have m := congrArg (fun j => Q*j) step
  rw [mul_left_comm Q 8,mul_left_comm Q 9,f] at m
  rw [mul_assoc]
  omega

theorem play_repeated {Q g h x t : ℕ} (unit : Nat.Coprime 2 Q)
    (base : Q=9*g+2^h) (delta : 3^h=g+2^h) (p : 0<t)
    (r : ℕ) (e : Q*x=9*g+(8*2^h)^r*t) :
    ∃ y, Plays ((h+1)*r) x y ∧ Q*y=9*g+(9*3^h)^r*t := by
  induction r generalizing x t with
  | zero => exact ⟨x,⟨by simp [Lasts],by simp⟩,by simpa using e⟩
  | succ r ih =>
    rw [pow_succ' (8*2^h),mul_assoc] at e
    obtain ⟨v,a,b⟩ := play_block unit base delta (by positivity : 0<(8*2^h)^r*t) e
    rw [mul_left_comm (9*3^h)] at b
    obtain ⟨y,f,c⟩ := ih (by positivity : 0<(9*3^h)*t) b
    refine ⟨y,?_,?_⟩
    · rw [Nat.mul_succ,Nat.add_comm]
      exact a.append f
    · rw [c,pow_succ];ring

end Collatz.RestartStudy.Packet
