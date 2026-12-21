import Relaunch.Lifts

/-! Count odd inputs, including the first and excluding the arrival state. -/
namespace Collatz.RestartStudy.Packet

def oddInputs : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x%2 + oddInputs n (shortStep x)

theorem oddInputs_add (m n x : ℕ) :
    oddInputs (m+n) x = oddInputs m x + oddInputs n (shortStep^[m] x) := by
  induction m generalizing x with
  | zero => simp [oddInputs]
  | succ m ih =>
    rw [Nat.succ_add, oddInputs, oddInputs, ih, Function.iterate_succ_apply, Nat.add_assoc]

theorem oddInputs_twos (n x : ℕ) : oddInputs n (2^n*x) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [oddInputs, pow_succ', mul_assoc]
    simpa [shortStep] using ih

theorem oddInputs_edge {x y j : ℕ} (h : 3*x+1=2^(1+j)*y) :
    shortStep^[1+j] x = y ∧ oddInputs (1+j) x = 1 := by
  rw [pow_add,mul_assoc] at h
  norm_num at h
  have h1 : x%2=1 := by omega
  have hx : shortStep x = 2^j*y := by rw [shortStep,if_neg (by omega)]; omega
  rw [Nat.add_comm, Function.iterate_succ_apply, oddInputs,hx,h1,oddInputs_twos,peel_twos]
  exact ⟨rfl,rfl⟩

theorem oddInputs_three {z : ℕ} (hz : z%8=7) : oddInputs 3 z = 3 := by
  have a : shortStep z = (3*z+1)/2 := by rw [shortStep,if_neg (by omega)]
  have b : shortStep (shortStep z) = (3*shortStep z+1)/2 := by
    rw [shortStep,if_neg (by omega)]
  simp only [oddInputs]
  omega

/-- The residue adjustment costs exactly four odd inputs, whatever the two gaps. -/
theorem arrival_lift {i j z u w : ℕ} (res : z%9=4)
    (a : 27*z+19=2^(6+i)*u) (b : 3*u+1=2^(1+j)*w) :
    z%576=535 ∧ shortStep^[6+i+(1+j)] z = w ∧ oddInputs (6+i+(1+j)) z = 4 := by
  obtain ⟨r,t⟩ := lift_steps res a b
  refine ⟨r,t,?_⟩
  have hz : z%8=7 := by omega
  have h : shortStep^[3] z = 2^(3+i)*u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<8)
    rw [first_three hz,a,pow_add,pow_add,mul_assoc,mul_assoc]
    ring
  have q : shortStep^[6+i] z = u := by
    rw [show 6+i=3+i+3 by omega,Function.iterate_add_apply,h,peel_twos]
  rw [oddInputs_add,q,(oddInputs_edge b).2,show 6+i=3+(3+i) by omega,
    oddInputs_add,oddInputs_three hz,h,oddInputs_twos]

/-- Concatenate the four-odd lift, the extra inverse steps and the trunk. -/
theorem exact_arrival {i j z u w d p x s q v : ℕ} (res : z%9=4)
    (a : 27*z+19=2^(6+i)*u) (b : 3*u+1=2^(1+j)*w)
    (h : shortStep^[d] w = x) (hp : oddInputs d w = p)
    (h' : shortStep^[s] x = v) (hq : oddInputs s x = q) :
    z%576=535 ∧ shortStep^[(6+i+(1+j))+(d+s)] z = v ∧
    oddInputs ((6+i+(1+j))+(d+s)) z = 4+(p+q) := by
  obtain ⟨r,t,k⟩ := arrival_lift res a b
  refine ⟨r,?_,?_⟩
  · rw [Nat.add_comm (6+i+(1+j)), Function.iterate_add_apply,t,Nat.add_comm d,
        Function.iterate_add_apply,h,h']
  · rw [oddInputs_add,k,t,oddInputs_add,h,hp,hq]

end Collatz.RestartStudy.Packet
