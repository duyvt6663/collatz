import Relaunch.Restart

namespace Collatz.RestartStudy

/-- Doubling the exponent adds exactly one power of two to the difference. -/
theorem stride (n : ℕ) : ∃ t : ℕ, t%2=1 ∧ 3^(6*2^n)=1+2^(n+3)*t := by
  induction n with
  | zero => exact ⟨91,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨k,o,h⟩ := ih
    refine ⟨k*(1+2^(n+2)*k),?_,?_⟩
    · rw [show n+2=n+1+1 by omega,pow_succ]
      simp [Nat.mul_mod,Nat.add_mod,o]
    · rw [pow_succ,←mul_assoc,pow_mul,h]
      ring

private theorem start_a (m : ℕ) : 3^(1+6*m)%8=3 ∧ 3^(1+6*m)%2=1 := by
  have h : (3:ℕ)^(1+6*m)%8=3 := by
    rw [pow_add,pow_mul, Nat.mul_mod, Nat.pow_mod (3^6) m 8]
    simp
  exact ⟨h,by omega⟩

private theorem nine_odd (b : ℕ) : 9^b%2=1 := by
  rw [Nat.pow_mod];simp

/-- Lifting a target congruence one bit at a time within a=1 mod 6. -/
theorem select_step (b N R : ℕ) :
    ∃ m z : ℕ, 9^b*(1+13*3^(1+6*m))=8*R+2^(N+3)*z := by
  induction N with
  | zero =>
    let m := 8*R
    have h := (start_a m).1
    have large : 8*R ≤ 9^b*(1+13*3^(1+6*m)) := by
      have pow : 8*R < 3^(1+6*m) :=
        lt_of_lt_of_le (Nat.lt_two_pow_self (n:=8*R))
          ((Nat.pow_le_pow_left (by decide : 2≤3) _).trans
           (Nat.pow_le_pow_right (by decide) (by unfold m;omega)))
      have := Nat.le_mul_of_pos_left (1+13*3^(1+6*m)) (by positivity : 0<9^b)
      omega
    have mult : 8 ∣ 9^b*(1+13*3^(1+6*m)) :=
      dvd_mul_of_dvd_right (by omega) _
    refine ⟨m,(9^b*(1+13*3^(1+6*m)))/8-R,?_⟩
    norm_num;omega
  | succ N ih =>
    obtain ⟨m,z,h⟩ := ih
    by_cases even : z%2=0
    · refine ⟨m,z/2,?_⟩
      rw [h,show N+1+3=N+3+1 by omega,pow_succ 2 (N+3),mul_assoc (2^(N+3)) 2,show 2*(z/2)=z by omega]
    · obtain ⟨t,o,e⟩ := stride N
      let w := 9^b*13*3^(1+6*m)*t
      have odd : w%2=1 := by
        unfold w
        simp [Nat.mul_mod,(start_a m).2,nine_odd,o]
      refine ⟨m+2^N,(z+w)/2,?_⟩
      rw [show 1+6*(m+2^N)=1+6*m+6*2^N by ring, pow_add 3 (1+6*m),e,
         show N+1+3=N+3+1 by omega,pow_succ 2 (N+3),mul_assoc (2^(N+3)) 2,
         show 2*((z+w)/2)=z+w by omega, mul_add (2^(N+3)) z,←add_assoc,←h]
      unfold w
      ring

/-- Produce a long initial A run, followed by exactly b B rows and an
    arbitrary odd return residue at binary precision e. -/
theorem select_return (b e y : ℕ) (l : 1≤b) :
    ∃ m z : ℕ, 9^b*(1+13*3^(1+6*m))=8^b*(y+2^e*z) := by
  obtain ⟨m,z,h⟩ := select_step b (3*b+e-3) (8^(b-1)*y)
  refine ⟨m,z,?_⟩
  rw [h,show 3*b+e-3+3=3*b+e by omega,pow_add, pow_mul, show (2:ℕ)^3=8 by decide,
    ←mul_assoc 8, ←pow_succ', Nat.sub_add_cancel l]
  ring

end Collatz.RestartStudy
