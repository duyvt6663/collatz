import Relaunch.FirstCancellation

/-!
Every trajectory missing 1 avoids the base interval. The finite descent
check uses kernel reduction.
-/
namespace Collatz.RestartStudy.StrictLabel
open ShortReversal RankFloor MinimumRecord VisitSites

private def drops (x : Nat) : Nat → Nat → Bool
  | 0, v => decide (v < x)
  | t+1, v => if v < x then true else drops x t (T v)

private def interval : Nat → Nat → Bool
  | 0, x => drops x 135 x
  | d+1, x => interval d x && interval d (x+2^d)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem table : interval 16 2 = true := by decide +kernel

private theorem read_interval {d a : Nat} (ok : interval d a = true)
    {x : Nat} (lo : a ≤ x) (hi : x < a+2^d) : drops x 135 x = true := by
  induction d generalizing a with
  | zero =>
    rw [Nat.pow_zero] at hi
    rw [show x = a by omega]
    exact ok
  | succ d ih =>
    rw [interval,Bool.and_eq_true] at ok
    rw [Nat.pow_succ] at hi
    by_cases h : x < a+2^d
    · exact ih ok.1 lo h
    · exact ih ok.2 (by omega) (by omega)

theorem positive (x : Nat) (xp : 0 < x) : 0 < T x := by
  unfold T
  split <;> omega

theorem run_pos {x : Nat} (xp : 0 < x) (j : Nat) : 0 < run j x := by
  induction j generalizing x with
  | zero => exact xp
  | succ j ih => exact ih (positive _ xp)

private theorem read_drop {x v t : Nat} (ok : drops x t v = true) :
    ∃ j ≤ t, run j v < x := by
  induction t generalizing v with
  | zero => exact ⟨0,Nat.le_refl _,of_decide_eq_true ok⟩
  | succ t ih =>
    rw [drops] at ok
    split at ok
    · exact ⟨0,Nat.zero_le _,by assumption⟩
    · obtain ⟨j,jt,h⟩ := ih ok
      exact ⟨j+1,by omega,h⟩

theorem onward {x t : Nat} (f : Fails x) : Fails (run t x) := by
  intro h
  obtain ⟨j,hj⟩ := h
  exact f ⟨t+j, by rw [run_add,hj]⟩

theorem small_hits {x : Nat} (xp : 0 < x) (h : x ≤ 65536) :
    ∃ j ≤ 135*x, run j x = 1 := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x = 1
    · exact ⟨0,Nat.zero_le _,e⟩
    obtain ⟨j,time,small⟩ := read_drop (read_interval table (x:=x) (by omega)
      (show x < 2+65536 by omega))
    obtain ⟨k,kt,g⟩ := ih _ small (run_pos xp j) (by omega)
    exact ⟨j+k,by omega,by rw [run_add,g]⟩

theorem floor {x : Nat} (xp : 0 < x) (f : Fails x) : 65536 < x := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨j,_,g⟩ := small_hits xp h
  exact f ⟨j,g⟩

end Collatz.RestartStudy.StrictLabel
