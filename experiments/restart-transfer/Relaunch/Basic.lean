import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The partial map with total function nextU and explicit domain Allowed. -/
namespace Collatz.RestartStudy

def Allowed (u : ℕ) : Prop := u%2=1 ∨ u%8=0
def nextU (u : ℕ) : ℕ := if u%2=1 then (3*u-1)/2 else 9*u/8
def Survives (u : ℕ) : Prop := ∀ k : ℕ, Allowed (nextU^[k] u)

theorem Survives.tail {u : ℕ} (h : Survives u) : Survives (nextU u) := by
  intro k
  rw [← Function.iterate_succ_apply]
  exact h _

theorem Survives.later {u : ℕ} (s : Survives u) (j : ℕ) :
    Survives (nextU^[j] u) := by
  intro i
  rw [← Function.iterate_add_apply]
  exact s _

theorem Survives.increase {u : ℕ} (s : Survives u) (p : 2≤u) (j : ℕ) :
    u+j ≤ nextU^[j] u := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := s j
    rw [Function.iterate_succ_apply',nextU]
    unfold Allowed at a
    split <;> omega

theorem odd_run_dvd {u t : ℕ} (_p : 2≤u) (allOdd : ∀ j<t, nextU^[j] u%2=1) :
    2^t ∣ u-1 := by
  have climb (i : ℕ) (hi : i≤t) : 2^i*(nextU^[i] u-1)=3^i*(u-1) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := allOdd i hi
      have e : 2*(nextU (nextU^[i] u)-1)=3*(nextU^[i] u-1) := by
        rw [nextU,if_pos h]; omega
      rw [Function.iterate_succ_apply',pow_succ 2,mul_assoc,e,mul_left_comm,
        ih (by omega),pow_succ' 3,mul_assoc]
  exact ((show Nat.Coprime 2 3 by decide).pow t t).dvd_of_dvd_mul_left
    ⟨_,(climb t le_rfl).symm⟩

theorem even_run_dvd {u t : ℕ} (s : Survives u)
    (allEven : ∀ j<t, nextU^[j] u%2=0) : 8^t ∣ u := by
  have climb (i : ℕ) (hi : i≤t) : 8^i*nextU^[i] u=9^i*u := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := allEven i hi
      have a := s i
      unfold Allowed at a
      have e : 8*nextU (nextU^[i] u)=9*nextU^[i] u := by
        rw [nextU,if_neg (by omega)]; omega
      rw [Function.iterate_succ_apply',pow_succ 8,mul_assoc,e,mul_left_comm,
        ih (by omega),pow_succ' 9,mul_assoc]
  exact ((show Nat.Coprime 8 9 by decide).pow t t).dvd_of_dvd_mul_left
    ⟨_,(climb t le_rfl).symm⟩

theorem Survives.returns {u : ℕ} (s : Survives u) (p : 2≤u) (B : ℕ) :
    ∃ j>B, nextU^[j] u%18=9 := by
  let x := nextU^[B] u
  have px : 2≤x := by unfold x; have := s.increase p B; omega
  have ev : ∃ i, nextU^[i] x%2=0 := by
    by_contra! bad
    have d := odd_run_dvd (t:=x-1) px (fun i _ => by have := bad i; omega)
    exact (Nat.lt_two_pow_self (n:=x-1)).not_ge (Nat.le_of_dvd (by omega) d)
  obtain ⟨i,ei⟩ := ev
  let y := nextU^[i] x
  have sy : Survives y := (s.later B).later i
  have py : 2≤y := by unfold y; have := (s.later B).increase px i; unfold x; omega
  have ex : ∃ k, nextU^[k] y%2=1 := by
    by_contra! bad
    have d := even_run_dvd (t:=y) sy (fun k _ => by have := bad k; omega)
    have h := Nat.le_of_dvd (by omega : 0<y) d
    exact (Nat.lt_two_pow_self (n:=y)).not_ge
      ((Nat.pow_le_pow_left (by decide : 2≤8) y).trans h)
  let k := Nat.find ex
  have ok : nextU^[k] y%2=1 := Nat.find_spec ex
  have kpos : 0<k := by
    by_contra! bad
    rw [show k=0 by omega,Function.iterate_zero_apply] at ok
    unfold y at ok
    omega
  have prev : nextU^[k-1] y%2≠1 := Nat.find_min ex (show k-1<k by omega)
  have a := sy (k-1)
  unfold Allowed at a
  have e : nextU^[k] y = 9*(nextU^[k-1] y/8) := by
    have t : nextU^[k] y=nextU (nextU^[k-1] y) := by
      rw [← Function.iterate_succ_apply' nextU,show (k-1).succ=k by omega]
    rw [t,nextU,if_neg prev]
    omega
  refine ⟨k+(i+B),by omega,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply nextU i B]
  change nextU^[k] y%18=9
  omega

end Collatz.RestartStudy
