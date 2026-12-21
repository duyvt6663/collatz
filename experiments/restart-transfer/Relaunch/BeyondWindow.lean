import Relaunch.BeyondPrefix

/-! A finite orbit can pass every restart window by an arbitrary margin. -/
namespace Collatz.RestartStudy

/-- Put Z = W_d 2^L. On the second B the full width is 27 * 8 Z.
    On the third B it is 27 * 64 Z, already beyond the window for every
    prior restart, including the root and date d. -/
def PastWindows (p : Path) (u d L : ℕ) : Prop :=
  let Z := blockWidth p 0 d * 2^L
  216*Z ≤ 12*(3^ternaryTime p d*(nextU u-1)) ∧
  ∀ i≤d, 21*(3^ternaryTime p i*nextU u)<1728*Z

theorem ReadsTo.past {p : Path} {u d L : ℕ} (a : ReadsTo p u d)
    (g : nextU^[d+1] u=1+39*2^L) (len : 3^ternaryTime p d≤L) :
    PastWindows p u d L := by
  have h := a.bounds
  dsimp only at h
  rw [trit_scale,g,show 1+39*2^L-1=39*2^L by omega] at h
  obtain ⟨l,r⟩ := h
  rw [mul_assoc,mul_assoc] at l r
  have low := Nat.le_of_mul_le_mul_left r (by decide)
  have high := Nat.le_of_mul_le_mul_left l (by decide)
  rw [show blockWidth p 0 d*(39*2^L)=39*(blockWidth p 0 d*2^L) by ring] at high
  rw [show blockWidth p 0 d*(1+39*2^L)=blockWidth p 0 d+39*(blockWidth p 0 d*2^L)
      by ring] at low
  have pos : 1≤nextU u := by rw [nextU];have := a.1;split <;> omega
  have diff := congrArg (fun y => 3^ternaryTime p d*y) (Nat.sub_add_cancel pos)
  simp only [mul_add,mul_one] at diff
  have w : 0<blockWidth p 0 d := lt_of_lt_of_le (by positivity) (p.block_lower 0 d)
  have z : 3^ternaryTime p d < blockWidth p 0 d * 2^L :=
    lt_of_le_of_lt len ((Nat.lt_two_pow_self (n:=L)).trans_le (Nat.le_mul_of_pos_left _ w))
  unfold PastWindows
  dsimp only
  constructor
  · omega
  · intro i le
    have e := time_later p i (d-i)
    rw [Nat.add_sub_of_le le] at e
    have h := Nat.mul_le_mul_right (nextU u)
      (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) e)
    omega

/-- A prescribed finite prefix ending at a restart, followed by arbitrarily
    many A rows, then exactly s legal B rows before a forbidden input. Already
    the third B is beyond the upper limit for *every* earlier jump window. -/
theorem Restart.beyond {p q : Path} {d : ℕ} (r : Restart p q d)
    (B s : ℕ) (pos : 3≤s) :
    ∃ u L, B≤L ∧ ReadsTo p u d ∧ nextU^[d+1] u=1+39*2^L ∧
      EndRuns u d L s ∧ PastWindows p u d L := by
  obtain ⟨u,L,len,a,g,h⟩ := r.terminate (B+3^ternaryTime p d) s (by omega)
  exact ⟨u,L,le_trans (Nat.le_add_right _ _) len,a,g,h,
    a.past g (le_trans (Nat.le_add_left _ _) len)⟩

end Collatz.RestartStudy
