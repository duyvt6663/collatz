import Relaunch.Basic

/-! Exact calendar alignment between ordinary shortcut readings and 535 mod 576. -/
namespace Collatz.RestartStudy.Packet

def shortStep (x : ℕ) : ℕ := if x%2=0 then x/2 else (3*x+1)/2

theorem peel_twos (n x : ℕ) : shortStep^[n] (2^n*x)=x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc]
    simpa [shortStep] using ih

theorem first_three {z : ℕ} (hz : z%8=7) :
    8 * shortStep^[3] z = 27*z+19 := by
  have a : shortStep z = (3*z+1)/2 := by rw [shortStep,if_neg (by omega)]
  have b : shortStep (shortStep z) = (3*shortStep z+1)/2 := by
    rw [shortStep,if_neg (by omega)]
  have c : shortStep (shortStep (shortStep z)) = (3*shortStep (shortStep z)+1)/2 := by
    rw [shortStep,if_neg (by omega)]
  change 8 * shortStep (shortStep (shortStep z)) = _
  omega

/-- The two identities used by the integer lift, with e = 6 + i and
f = 1 + j. The congruence choosing i is checked separately. -/
theorem lift_steps {i j z u w : ℕ} (res : z%9=4)
    (a : 27*z+19=2^(6+i)*u) (b : 3*u+1=2^(1+j)*w) :
    z%576=535 ∧ shortStep^[6+i+(1+j)] z = w := by
  rw [pow_add, mul_assoc] at a b
  have z8 : z%8=7 := by norm_num at a; omega
  have odd : u%2=1 := by norm_num at b; omega
  have c := first_three z8
  have h : shortStep^[3] z = 2^(3+i)*u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<8)
    rw [c,a,pow_add,mul_assoc]
    ring
  have q : shortStep^[6+i] z = u := by
    rw [show 6+i=3+i+3 by omega,Function.iterate_add_apply,h,peel_twos]
  have t : shortStep u = 2^j*w := by
    rw [shortStep, if_neg (by omega),b]
    norm_num
  constructor
  · norm_num at a
    omega
  · rw [Nat.add_comm,Function.iterate_add_apply,q, Nat.add_comm 1 j,
        Function.iterate_succ_apply,t,peel_twos]

theorem align_clock {i j z u w b x r G : ℕ} (res : z%9=4)
    (a : 27*z+19=2^(6+i)*u) (c : 3*u+1=2^(1+j)*w)
    (hx : x=2^b*r) (odd : r%2=1) (eq : 3*r+1=2*w)
    (delay : 6+i+(1+j)=G+(b+1)) (t : ℕ) (ht : b<t) :
    shortStep^[G+t] z = shortStep^[t] x := by
  have f := (lift_steps res a c).2
  have g : shortStep^[b+1] x = w := by
    rw [hx,Function.iterate_succ_apply',peel_twos,shortStep,if_neg (by omega),eq]
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show b+1≤t by omega)
  rw [show G+t=k+(6+i+(1+j)) by omega, Function.iterate_add_apply, f,
    show t=k+(b+1) by omega, Function.iterate_add_apply, g]

end Collatz.RestartStudy.Packet
