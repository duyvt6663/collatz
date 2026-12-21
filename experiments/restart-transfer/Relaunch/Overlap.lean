import Relaunch.RestartSize
import Relaunch.Restart

namespace Collatz.RestartStudy

def coord (p : Path) (s : Bool) (i : ℕ) : ℤ :=
  if s then -(mag p s i : ℤ) else (mag p s i : ℤ)

def delta (p q : Path) (s t : Bool) (i j : ℕ) :=
  (coord p s i - coord q t j).natAbs

theorem Locked.affine {p : Path} {s : Bool} {N T i : ℕ} (l : Locked p s N T)
    (a : N≤ i) (b : i<T) :
    if p.kind i then 2*coord p s (i+1)=3*coord p s i-1
    else 8*coord p s (i+1)=9*coord p s i := by
  have e := p.move i
  have u := l i a b
  have g := p.good i
  have f := p.good (i+1)
  unfold Good at g f
  unfold Edge val width at e
  unfold coord mag
  cases k : p.kind i <;> cases s <;>
    simp only [k,width,Bool.false_eq_true,if_false,if_true] at e u ⊢ <;>
    (obtain ⟨_,w,z⟩ := e; first | (rw [show p.digit i=7 by omega] at z; omega)
                                  | (rw [show p.digit i=1 by omega] at z; omega)
                                  | (rw [show p.digit i=0 by omega] at z; omega))

theorem delta_dvd {p q : Path} {s t : Bool} {H T d : ℕ}
    (lp : Locked p s H T) (lq : Locked q t H T) (same : Follows p q d)
    (i n : ℕ) (a : H≤ i) (b : d+i+n≤T) :
    2^n ∣ delta p q s t (d+i) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have u := lp.affine (i:=d+i) (by omega) (by omega)
    have v := lq.affine (i:=i) a (by omega)
    rw [same i] at u
    have k := ih (i+1) (by omega) (by omega)
    rw [←Nat.add_assoc d i 1] at k
    cases z : q.kind i <;> simp only [z,Bool.false_eq_true,if_false,if_true] at u v
    · have h : 8 * delta p q s t (d+i+1) (i+1) = 9 * delta p q s t (d+i) i := by
        unfold delta;omega
      apply ((show Nat.Coprime 2 9 by decide).pow_left (n+1)).dvd_of_dvd_mul_left
      rw [←h, pow_succ']
      exact Nat.mul_dvd_mul (by decide : 2∣8) k
    · have h : 2 * delta p q s t (d+i+1) (i+1) = 3 * delta p q s t (d+i) i := by
        unfold delta;omega
      apply ((show Nat.Coprime 2 3 by decide).pow_left (n+1)).dvd_of_dvd_mul_left
      rw [←h, pow_succ']
      exact Nat.mul_dvd_mul_left 2 k

/-- Two restarts in a long common quiet interval would need both to
    represent the same signed integer and to have different magnitudes. -/
theorem no_overlap {p q : Path} {s t : Bool} {H T d : ℕ}
    (lp : Locked p s H T) (lq : Locked q t H T) (same : Follows p q d)
    (far : 24*H+30≤d) (room : 5*(d+H)+6≤T) : False := by
  have short : Locked p s H (d+H) := fun i a b => lp i a (by omega)
  have high := short.large (4*H+5) (by omega)
  have low := mag_upper q t H
  have hi := mag_upper p s (d+H)
  have dx : 0 < delta p q s t (d+H) H ∧
      delta p q s t (d+H) H < 2^(4*(d+H)+5+1) := by
    rw [pow_succ]
    unfold delta coord
    cases s <;> cases t <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega
  have e := delta_dvd lp lq same H (4*(d+H)+5+1) le_rfl (by omega)
  exact dx.2.not_ge (Nat.le_of_dvd dx.1 e)

end Collatz.RestartStudy
