import Relaunch.PhaseCode

/-! Common changes of integer lifts at two different earlier odd counts. -/

namespace Collatz.RestartStudy.PhaseChanges

/-- At a pair boundary, h bits remain and p is one more than the odd count. -/
def Lift (v A : Int) (q h p : Nat) : Prop :=
  2^h ∣ (A-v).natAbs ∧ q*3^p ∣ A.natAbs ∧
  -(↑(q * 3^p * 2^h : Nat) : Int) ≤ 2*A ∧
  2*A < (↑(q * 3^p * 2^h : Nat) : Int)

private theorem both {q h p x : Nat} (hq : Nat.Coprime 2 q)
    (hb : 2^h ∣ x) (ht : q*3^p ∣ x) : q*3^p*2^h ∣ x := by
  have hh : Nat.Coprime 2 (q*3^p) :=
    hq.mul_right ((show Nat.Coprime 2 3 by decide).pow_right p)
  exact (hh.pow_left h).symm.mul_dvd_of_dvd_of_dvd ht hb

private theorem subDvd {a b : Int} {m : Nat}
    (h : m ∣ a.natAbs) (g : m ∣ b.natAbs) : m ∣ (a-b).natAbs :=
  Int.ofNat_dvd_left.mp (Int.dvd_sub (Int.ofNat_dvd_left.mpr h)
    (Int.ofNat_dvd_left.mpr g))

private theorem difference {v A B : Int} {m : Nat}
    (a : m ∣ (A-v).natAbs) (b : m ∣ (B-v).natAbs) :
    m ∣ (A-B).natAbs := by
  rw [show A-B = (A-v)-(B-v) by omega]
  exact subDvd a b

/-- A lift that stays unchanged until p increases to p' is also the lift
at the original position with p' factors of three. -/
theorem extend {v A : Int} {q h p p' : Nat}
    (ha : Lift v A q h p) (le : p ≤ p') (ht : q*3^p' ∣ A.natAbs) :
    Lift v A q h p' := by
  have s : q * 3^p * 2^h ≤ q * 3^p' * 2^h :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))
  obtain ⟨hb,_,lo,hi⟩ := ha
  exact ⟨hb,ht,by omega,by omega⟩

theorem unique {v A B : Int} {q h p : Nat}
    (hq : Nat.Coprime 2 q) (a : Lift v A q h p) (b : Lift v B q h p) : A=B := by
  obtain ⟨ha,ta,la,ua⟩ := a
  obtain ⟨hb,tb,lb,ub⟩ := b
  by_cases he : A=B
  · exact he
  have pos : 0 < (A-B).natAbs := by omega
  have := Nat.le_of_dvd pos (both hq (difference ha hb) (subDvd ta tb))
  omega

/-- The common size R is the absolute difference between the two lifts. -/
structure Move (R q h p w : Nat) : Prop where
  dyadic : 2^h ∣ 2^w * R
  triadic : q*3^p ∣ R
  bound : R ≤ q*3^(p+w)*2^h

/-- A change completed within w dates. The actual end can be truncated. -/
theorem move {v A B : Int} {q h h' p p' w : Nat}
    (a : Lift v A q h p) (b : Lift v B q h' p')
    (hh : h' ≤ h) (hw : h ≤ w+h') (hp : p ≤ p') (pw : p' ≤ p+w) :
    Move (A-B).natAbs q h p w := by
  obtain ⟨ha,ta,la,ua⟩ := a
  obtain ⟨hb,tb,lb,ub⟩ := b
  constructor
  · have hd : 2^h' ∣ (A-B).natAbs :=
      difference (Nat.dvd_trans (Nat.pow_dvd_pow _ hh) ha) hb
    apply Nat.dvd_trans (Nat.pow_dvd_pow 2 hw)
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) hd
  · exact subDvd ta (Nat.dvd_trans
      (Nat.mul_dvd_mul (Nat.dvd_refl _) (Nat.pow_dvd_pow 3 hp)) tb)
  · have m : q*3^p*2^h ≤ q*3^(p+w)*2^h := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have m' : q*3^p'*2^h' ≤ q*3^(p+w)*2^h :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) pw))
        (Nat.pow_le_pow_right (by decide) hh)
    omega

private theorem cross {R q h p h' p' w : Nat} (hq : Nat.Coprime 2 q) (hr : 0<R)
    (a : Move R q h p w) (b : Move R q h' p' w) :
    q*3^p'*2^h ≤ 2^w * R :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.pow_pos (by decide)) hr)
    (both hq a.dyadic (Nat.dvd_mul_left_of_dvd b.triadic _))

/-- Mixing the binary divisibility from one move with the ternary
divisibility from the other confines both starting positions. -/
theorem positions {R q h p h' p' w : Nat} (hq : Nat.Coprime 2 q)
    (pos : 0<q) (hr : 0<R) (a : Move R q h p w) (b : Move R q h' p' w) :
    h ≤ h'+3*w ∧ p' ≤ p+2*w := by
  have l := cross hq hr a b
  constructor
  · have e : q*3^p'*2^h ≤ q*3^p'*(2^h' * (2^w*2^w*2^w)) := by
      calc
        _ ≤ 2^w * R := l
        _ ≤ 2^w * (q*3^(p'+w)*2^h') := Nat.mul_le_mul_left _ b.bound
        _ = q*3^p'*(2^h' * (2^w*3^w)) := by rw [Nat.pow_add]; ac_rfl
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          rw [Nat.mul_assoc]
          apply Nat.mul_le_mul_left
          rw [←Nat.mul_pow]
          exact Nat.pow_le_pow_left (by decide) w
    have ee := Nat.le_of_mul_le_mul_left e (Nat.mul_pos pos (Nat.pow_pos (by decide)))
    rw [←Nat.pow_add,←Nat.pow_add,←Nat.pow_add] at ee
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ee
    omega
  · have e : q*2^h*3^p' ≤ q*2^h*(3^p*(3^w*3^w)) := by
      calc
        _ = q*3^p'*2^h := by ac_rfl
        _ ≤ 2^w * R := l
        _ ≤ 2^w * (q*3^(p+w)*2^h) := Nat.mul_le_mul_left _ a.bound
        _ = q*2^h*(3^p*(2^w*3^w)) := by rw [Nat.pow_add]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)))
    have ee := Nat.le_of_mul_le_mul_left e (Nat.mul_pos pos (Nat.pow_pos (by decide)))
    rw [←Nat.pow_add,←Nat.pow_add] at ee
    have := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp ee
    omega

/-- If both paths complete the same nonzero change quickly, the difference
in their earlier counts is small. The two interior counts are Lipschitz in
the positions, since they are counts in the same binary word. -/
theorem distance {R q h p h' p' w k k' s s' : Nat}
    (hq : Nat.Coprime 2 q) (pos : 0<q) (hr : 0<R)
    (a : Move R q h p w) (b : Move R q h' p' w)
    (ka : p = k+s+1) (kb : p'=k'+s'+1)
    (lip : (s ≤ s' ∧ s'+h' ≤ s+h) ∨ (s' ≤ s ∧ s+h ≤ s'+h')) :
    h ≤ h'+3*w ∧ h' ≤ h+3*w ∧ k ≤ k'+5*w ∧ k' ≤ k+5*w := by
  have ha := positions hq pos hr a b
  have hb := positions hq pos hr b a
  omega

end Collatz.RestartStudy.PhaseChanges
