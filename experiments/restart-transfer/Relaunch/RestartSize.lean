import Relaunch.DigitLift

namespace Collatz.RestartStudy

def mag (p : Path) (neg : Bool) (j : ℕ) :=
  if neg then (p.node j).scale - (p.node j).base else (p.node j).base

def Locked (p : Path) (neg : Bool) (N T : ℕ) :=
  ∀ j, N≤j → j<T → if neg then p.digit j+1=width (p.kind j) else p.digit j=0

theorem mag_pos (p : Path) (s : Bool) (j : ℕ) : 0 < mag p s j := by
  have q := p.good j
  unfold Good at q
  unfold mag; split <;> omega

theorem mag_upper (p : Path) (s : Bool) (j : ℕ) : mag p s j < 2^(4*j+5) := by
  have up : (p.node j).scale < 2^(4*j+5) := by
    induction j with
    | zero => rw [p.start]; decide
    | succ j ih =>
      have t := p.move j
      unfold Edge at t
      rw [show 4*(j+1)+5=4*j+5+4 by omega,pow_add,show (2:ℕ)^4=16 by decide]
      split at t <;> omega
  have q := p.good j
  unfold Good at q
  unfold mag; split <;> omega

theorem Locked.grow {p : Path} {s : Bool} {N T : ℕ} (lock : Locked p s N T)
    {j : ℕ} (lo : N≤j) (hi : j<T) :
    9*mag p s j ≤ 8*mag p s (j+1) := by
  have a := lock j lo hi
  have e := p.move j
  have q := p.good j
  have r := p.good (j+1)
  unfold Good at q r
  unfold mag
  unfold Edge val at e
  unfold width at a
  cases s <;> cases h : p.kind j <;>
    simp only [h,Bool.false_eq_true,if_false,if_true] at a e ⊢
  · rw [a,mul_zero] at e; omega
  · rw [a,mul_zero] at e; omega
  · rw [show p.digit j=7 by omega] at e; omega
  · rw [show p.digit j=1 by omega] at e; omega

theorem Locked.large {p : Path} {s : Bool} {N T : ℕ} (lock : Locked p s N T)
    (k : ℕ) (l : N + 6*k ≤ T) : 2^k ≤ mag p s T := by
  induction k generalizing T with
  | zero => exact mag_pos p s T
  | succ k ih =>
    obtain ⟨t,rfl⟩ : ∃ t, T=t+6 := ⟨T-6,by omega⟩
    have m : Locked p s N t := fun j g h => lock j g (by omega)
    have b := ih m (by omega)
    have c₀ := lock.grow (j:=t) (by omega) (by omega)
    have c₁ := lock.grow (j:=t+1) (by omega) (by omega)
    have c₂ := lock.grow (j:=t+2) (by omega) (by omega)
    have c₃ := lock.grow (j:=t+3) (by omega) (by omega)
    have c₄ := lock.grow (j:=t+4) (by omega) (by omega)
    have c₅ := lock.grow (j:=t+5) (by omega) (by omega)
    rw [pow_succ]
    simp only [Nat.add_assoc,Nat.reduceAdd] at c₁ c₂ c₃ c₄ c₅
    omega

end Collatz.RestartStudy
