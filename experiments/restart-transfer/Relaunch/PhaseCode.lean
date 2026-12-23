import Relaunch.FirstLoss

/-!
Arithmetic of the pair boundaries in ParityExtension.md.
The count on a boundary includes the extra one in the exponent of three.
-/
namespace Collatz.RestartStudy.PhaseCode

def Residue (k : Nat) (v a M : Int) : Prop :=
  ∃ t : Int, 3^k * a = v + M*t

def Short (k : Nat) (V Z M : Int) : Prop :=
  ∃ v z : Int, v ≠ 0 ∧ z ≠ 0 ∧ -V ≤ v ∧ v ≤ V ∧ -Z ≤ z ∧ z ≤ Z ∧
    Residue k v z M

private theorem oddPow (k : Nat) : (3:Int)^k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Int.pow_succ, Int.mul_emod, ih]; decide

private theorem cancelThree {k r : Nat} {x t : Int}
    (h : 3^k * x = 2^r * t) : ∃ d : Int, x = 2^r * d := by
  induction r generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ r ih =>
    rw [Int.pow_succ] at h
    have eq : (3^k*x)%2 = 0 := by
      rw [h, show (2:Int)^r*2*t = 2*(2^r*t) by grind]
      omega
    rw [Int.mul_emod,oddPow] at eq
    have hx : (2:Int) ∣ x := Int.dvd_of_emod_eq_zero (by omega)
    obtain ⟨y,hy⟩ := hx
    rw [hy] at h
    obtain ⟨d,hd⟩ := ih (x := y) (by grind)
    exact ⟨d,by rw [Int.pow_succ]; grind⟩

/-- The defect of a pair is integral, including on the final pair. -/
theorem defect {k e r : Nat} {v a b : Int}
    (left : Residue k v a (4*2^r)) (right : Residue (k+e) v b (2^r)) :
    ∃ d : Int, 3^e*b-a=2^r*d := by
  obtain ⟨u,hu⟩ := left
  obtain ⟨w,hw⟩ := right
  rw [Int.pow_add] at hw
  exact cancelThree (k := k) (t := w-4*u) (by grind)

/-- If the phases at both ends have magnitude below 1/16, the defect vanishes. -/
theorem unmarked {e : Nat} {M a b d : Int} (he : e ≤ 2) (pos : 0 < M)
    (left : -M < 4*a ∧ 4*a < M) (right : -M < 16*b ∧ 16*b < M)
    (eq : 3^e*b-a=M*d) : d=0 := by
  have h : -M < M*d ∧ M*d < M := by
    rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with h|h|h <;> subst e <;>
      simp [Int.pow_succ] at eq <;> omega
  by_cases lo : d ≤ -1
  · have := Int.mul_le_mul_of_nonneg_left lo (Int.le_of_lt pos)
    omega
  by_cases hi : 1 ≤ d
  · have := Int.mul_le_mul_of_nonneg_left hi (Int.le_of_lt pos)
    omega
  omega

def Code (s : Nat) (k : Nat → Nat) (q a d : Nat → Int) : Prop :=
  ∀ i, i < s → k i ≤ k (i+1) ∧
    3^(k (i+1) - k i)*a (i+1) - a i = q i*d i

/-- The two vectors have the same defects, with common pair counts. -/
theorem telescope {s : Nat} {k : Nat → Nat} {q a b d : Nat → Int}
    (ca : Code s k q a d) (cb : Code s k q b d) :
    3^(k 0)*(a 0-b 0) = 3^(k s)*(a s-b s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [ih (fun i h => ca i (by omega)) (fun i h => cb i (by omega))]
    obtain ⟨le,ha⟩ := ca s (by omega)
    obtain ⟨_,hb⟩ := cb s (by omega)
    have e : (3:Int)^(k (s+1)) = 3^(k s)*3^(k (s+1)-k s) := by
      rw [← Int.pow_add,Nat.add_sub_of_le le]
    rw [e]
    have eq : a s-b s = 3^(k (s+1)-k s)*(a (s+1)-b (s+1)) := by grind
    rw [eq,Int.mul_assoc]

/-- At every block free of a short fraction the defect code determines
the frequency, even if its possible values depend on the revealed counts. -/
theorem injective {s : Nat} {k : Nat → Nat} {q a b d : Nat → Int}
    {v w V Z M : Int} (sm : V < M)
    (free : ¬Short (k s) V Z M)
    (hv : 0 < v ∧ v ≤ V) (hw : 0 < w ∧ w ≤ V)
    (ra : Residue (k 0) v (a 0) M) (rb : Residue (k 0) w (b 0) M)
    (aa : -Z ≤ 2*a s ∧ 2*a s < Z) (bb : -Z ≤ 2*b s ∧ 2*b s < Z)
    (ca : Code s k q a d) (cb : Code s k q b d) : v=w := by
  have eq := telescope ca cb
  obtain ⟨i,hi⟩ := ra
  obtain ⟨j,hj⟩ := rb
  have fin : 3^(k s)*(a s-b s) = v-w+M*(i-j) := by
    rw [← eq,Int.mul_sub,hi,hj]
    grind
  by_cases h : v=w
  · exact h
  exfalso
  apply free
  refine ⟨v-w,a s-b s,by omega,?_,by omega,by omega,by omega,
    by omega,i-j,fin⟩
  intro zero
  rw [zero,Int.mul_zero] at fin
  have dv : M ∣ v-w := ⟨j-i,by grind⟩
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega)
  omega

end Collatz.RestartStudy.PhaseCode
