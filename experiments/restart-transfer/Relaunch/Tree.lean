import Relaunch.Budget

/-! A smaller interval checked entirely in the kernel. Branch on
    the low digits of the parameter of an arithmetic progression. -/
namespace Collatz.RestartStudy.Packet

def tree : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, r => r==0
  | n+1, x, s, r =>
    if r=0 then true else
    let a := (x+1)%2
    let b := (8-x*s%8)%8
    tree n ((3*(x+s*a)-1)/2) (3*s) ((r+1-a)/2) &&
    tree n (9*(x+s*b)/8) (9*s) ((r+7-b)/8)

private theorem bits {s x t : ℕ} (unit : s*s%8=1) :
    ((x+s*t)%2=1 → t%2=(x+1)%2) ∧
    ((x+s*t)%8=0 → t%8=(8-x*s%8)%8) := by
  have odd : s%2=1 := by
    have h : s*s%2=1 := by omega
    rw [Nat.mul_mod] at h
    by_contra! bad
    rw [show s%2=0 by omega] at h
    omega
  constructor
  · intro ok
    rw [Nat.add_mod,Nat.mul_mod,odd] at ok
    omega
  · intro ok
    have h : (x+s*t)*s%8=0 := by rw [Nat.mul_mod,ok];simp
    rw [Nat.add_mul,show s*t*s=s*s*t by ring,Nat.add_mod,
      Nat.mul_mod (s*s),unit] at h
    omega

private theorem next_unit {s : ℕ} (unit : s*s%8=1) :
    (3*s)*(3*s)%8=1 ∧ (9*s)*(9*s)%8=1 := by
  rw [show 3*s*(3*s)=9*(s*s) by ring,show 9*s*(9*s)=81*(s*s) by ring]
  omega

theorem tree_sound {n x s r : ℕ} (h : tree n x s r=true) (unit : s*s%8=1)
    (t : ℕ) (lt : t<r) : ¬∀ i<n, Allowed (nextU^[i] (x+s*t)) := by
  induction n generalizing x s r t with
  | zero => simp [tree] at h; omega
  | succ n ih =>
    intro ok
    have start : Allowed (x+s*t) := ok 0 (by omega)
    have rest (i : ℕ) (l : i<n) : Allowed (nextU^[i] (nextU (x+s*t))) := by
      rw [←Function.iterate_succ_apply]
      exact ok _ (by omega)
    rw [tree,if_neg (by omega : r≠0)] at h
    obtain ⟨ha,hb⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨ua,ub⟩ := next_unit unit
    obtain ⟨a,b⟩ := bits (x:=x) (t:=t) unit
    rcases start with u|u
    · have v := a u
      have step : nextU (x+s*t) = (3*(x+s*((x+1)%2))-1)/2 + 3*s*(t/2) := by
        have e : x+s*t = (x+s*((x+1)%2))+2*(s*(t/2)) := by
          rw [←v]
          calc
            _ = x+s*(t%2+2*(t/2)) := by rw [Nat.mod_add_div]
            _ = _ := by ring
        rw [nextU,if_pos u,e]
        rw [Nat.mul_assoc 3 s]
        omega
      rw [step] at rest
      exact ih ha ua (t/2) (by omega) rest
    · have v := b u
      have step : nextU (x+s*t) = 9*(x+s*((8-x*s%8)%8))/8 + 9*s*(t/8) := by
        have e : x+s*t = (x+s*((8-x*s%8)%8))+8*(s*(t/8)) := by
          rw [←v]
          calc
            _ = x+s*(t%8+8*(t/8)) := by rw [Nat.mod_add_div]
            _ = _ := by ring
        rw [nextU,if_neg (by omega),e,Nat.mul_assoc 9 s]
        omega
      rw [step] at rest
      exact ih hb ub (t/8) (by omega) rest

set_option maxHeartbeats 8000000 in
theorem tree_checked : tree 28 3 3 (2^16)=true := by decide +kernel

theorem small_cap_fails {B n : ℕ} (b : B≤174764) (late : 28≤n) : ¬Passes B n := by
  apply coverage_excludes (N:=28) (K:=2^16) _ (by omega) late
  intro k p l
  have bad := tree_sound tree_checked (by decide) (k-1) (by omega)
  rw [show 3+3*(k-1)=3*k by omega] at bad
  exact bad

end Collatz.RestartStudy.Packet
