import Relaunch.Recover
import Relaunch.Forward

/-! A fixed budget at arbitrarily large depths is equivalent to one
    ordinary infinite survivor. The finite tests need not be nested. -/
namespace Collatz.RestartStudy.Packet

private theorem budget (u : ℕ) (w : ℕ → Bool) (n : ℕ) :
    ∃ H, 36*u*Mul w n ≤ H*Den w n ∧ H*Den w n ≤ (36*u+1)*Mul w n := by
  have dm : Den w n ≤ Mul w n := by
    induction n with
    | zero => simp [Den,Mul]
    | succ i ih =>
      rw [Den,Mul]
      exact Nat.mul_le_mul ih (by unfold width factor; split <;> decide)
  let a := 36*u*Mul w n
  let b := Den w n
  have eq := Nat.mod_add_div a b
  have lt := Nat.mod_lt a (show 0<b from Den_pos _ _)
  refine ⟨a/b+1,?_⟩
  rw [Nat.mul_comm (a/b+1),Nat.mul_add,Nat.mul_one, Nat.add_mul (36*u),Nat.one_mul]
  change a ≤ b*(a/b)+b ∧ b*(a/b)+b ≤ a+Mul w n
  change b ≤ Mul w n at dm
  omega

theorem passes_of_survivor {u : ℕ} (s : Survives u) (p : 2≤u) (even : u%2=0)
    (n : ℕ) : Passes (36*u+1) n := by
  let x (i : ℕ) := nextU^[i] u
  let w (i : ℕ) := decide (x i%2=1)
  let r (i : ℕ) := (x i : ℤ)
  obtain ⟨H,bound,cap⟩ := budget u w (n+1)
  let T := (15*((↑(n+1) : ℤ)+1)+54)*H+1
  have room : Room T H (n+1) := by unfold Room T;omega
  have path (i : ℕ) (_ : i<n+1) :
      Allowed (x i) ∧ (w i=decide (x i%2=1)) ∧ nextU (x i)=x (i+1) :=
    ⟨s i,rfl,(Function.iterate_succ_apply' _ i u).symm⟩
  have first : w 0=false := by
    change decide (u%2=1)=false
    exact decide_eq_false (by omega)
  refine ⟨w,T,H,r,first,room,cap,?_,forward_dense (x:=x) p path room bound (fun _ _ => .refl _)⟩
  intro i l
  obtain ⟨ok,o,step⟩ := path i l
  unfold Allowed at ok
  unfold r
  rw [o,←step,nextU]
  by_cases b : x i%2=1 <;>
    simp only [b,decide_true,decide_false,if_true,if_false,Bool.false_eq_true] <;>
    unfold Int.ModEq <;> apply congrArg (fun x : ℤ => x % (4*T)) <;> omega

theorem survivor_iff_packets :
    (∃ u, u%18=9 ∧ Survives u) ↔ ∃ B, ∀ N, ∃ n≥N, Passes B n := by
  constructor
  · rintro ⟨u,root,s⟩
    have p : 2≤u := by omega
    obtain ⟨j,jp,f⟩ := s.returns p 0
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
    have g := s.increase p k
    have even : nextU^[k] u%2=0 := by
      rw [Function.iterate_succ_apply',nextU] at f
      split at f <;> omega
    exact ⟨36*(nextU^[k] u)+1,fun n => ⟨n,le_rfl,
      passes_of_survivor (s.later k) (by omega) even n⟩⟩
  · rintro ⟨B,ok⟩
    obtain ⟨y,p,_,_,s⟩ := unbounded_passes ok
    obtain ⟨j,_,f⟩ := s.returns (by omega) 0
    exact ⟨nextU^[j] y,f,s.later j⟩

end Collatz.RestartStudy.Packet
