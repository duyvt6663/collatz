import Relaunch.PhaseChanges

/-! Finite identities for the signed sample code and for separation of blocks. -/
namespace Collatz.RestartStudy.SignedEnergy

/-- Sum the final squares over all signs, starting at x. -/
def allSquares (x : Int) : List Int → Int
  | [] => x*x
  | a :: l => allSquares (x+a) l + allSquares (x-a) l

def energy : List Int → Int
  | [] => 0
  | a :: l => a*a + energy l

theorem variance (l : List Int) (x : Int) :
    allSquares x l = 2^l.length * (x*x + energy l) := by
  induction l generalizing x with
  | nil => simp [allSquares, energy]
  | cons a l ih =>
    rw [allSquares, ih, ih, energy, List.length_cons, Int.pow_succ]
    grind

/-- Distance from the integer lattice in units of M, with a strict cutoff. -/
def close (x M r : Int) : Prop := ∃ t : Int, -M < r*(x-M*t) ∧ r*(x-M*t) < M

/-- If a signed sample is outside the central cell and the total is invisible,
the other samples together must be visible. -/
theorem hidden {x y M : Int} (outside : ¬close x M 32)
    (invisible : close (x+y) M 64) : ¬close y M 64 := by
  obtain ⟨i,lo,hi⟩ := invisible
  rintro ⟨j,ll,hh⟩
  apply outside
  refine ⟨i-j,?_⟩
  rw [Int.mul_sub M i j]
  omega

theorem flip {x M r : Int} (a : close (-x) M r) : close x M r := by
  obtain ⟨i,lo,hi⟩ := a
  refine ⟨-i,?_⟩
  rw [Int.mul_neg, show x - -(M*i) = -(-x-M*i) by omega, Int.mul_neg]
  omega

/-- The two centered numerators a,b have denominators 4M and M. -/
theorem noChange {a b M d : Int} {e : Nat} (he : e ≤ 2) (pos : 0 < M)
    (lo : -(4*M) < 14*a ∧ 14*a < 4*M) (hi : -M < 14*b ∧ 14*b < M)
    (eq : 3^e*b-a=M*d) : 3^e*b = a := by
  have h : -M < M*d ∧ M*d < M := by
    rcases (show e=0 ∨ e=1 ∨ e=2 by omega) with z|z|z <;> subst e <;>
      simp [Int.pow_succ] at eq <;> omega
  have hv := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (show M ∣ M*d from ⟨d,rfl⟩) (by omega)
  omega

open PhaseCode

/-- Two small witnesses for the same power-of-two modulus can be
cross-multiplied even when both are even. -/
theorem eliminate {k t : Nat} {V V' U U' M : Int}
    (h : Residue k V U M) (g : Residue (k+t) V' U' M)
    (sm : (3^t * U' * V - U*V').natAbs < M.natAbs) :
    3^t * U' * V = U*V' := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  rw [Int.pow_add] at hy
  have dv : M ∣ 3^t*U'*V - U*V' := by
    refine ⟨U*y - 3^t*U'*x,?_⟩
    rw [show V = 3^k*U-M*x by omega, show V' = 3^k*3^t*U'-M*y by omega]
    grind
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv sm
  omega

/-- Marked counts less than a quarter scale apart cluster within eight
times the smaller scale. -/
theorem spacing {k t H h : Nat} {V V' U U' : Int}
    (big : 128*h ≤ H) (pos : 0<h) (near : 4*t ≤ H)
    (a : U.natAbs ≤ 2^(3*h)) (b : V.natAbs ≤ 2^(5*h))
    (a' : U'.natAbs ≤ 2^(3*h)) (b' : V'.natAbs ≤ 2^(5*h))
    (nz : U' ≠ 0) (nv : V ≠ 0)
    (r : Residue k V U (2^(H-2*h))) (s : Residue (k+t) V' U' (2^(H-2*h))) :
    t ≤ 8*h := by
  have uv : U.natAbs * V'.natAbs ≤ 2^(8*h) := by
    have := Nat.mul_le_mul a b'
    rw [← Nat.pow_add, show 3*h+5*h=8*h by omega] at this
    exact this
  have vu : U'.natAbs * V.natAbs ≤ 2^(8*h) := by
    have := Nat.mul_le_mul a' b
    rw [← Nat.pow_add, show 3*h+5*h=8*h by omega] at this
    exact this
  have hh : 3^t * U' * V = U*V' := by
    apply eliminate r s
    apply Nat.lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    change 3^t * U'.natAbs * V.natAbs + U.natAbs * V'.natAbs < 2^(H-2*h)
    rw [Nat.mul_assoc]
    have th : 3^t ≤ 2^(2*t) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have bound := Nat.mul_le_mul th vu
    rw [← Nat.pow_add] at bound
    have bound' : 2^(8*h) ≤ 2^(2*t+8*h) := Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.lt_of_le_of_lt (m := 2^(2*t+8*h+1))
    · rw [Nat.pow_succ]
      omega
    · exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mpr (by omega)
  have hh' := congrArg Int.natAbs hh
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hh'
  change 3^t * U'.natAbs * V.natAbs = U.natAbs * V'.natAbs at hh'
  have div : 3^t ∣ U.natAbs * V'.natAbs :=
    ⟨U'.natAbs*V.natAbs,by rw [← hh',Nat.mul_assoc]⟩
  have nzp : 0 < U.natAbs * V'.natAbs := by
    rw [← hh']
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Int.natAbs_pos.mpr nz))
      (Int.natAbs_pos.mpr nv)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) t)
    (Nat.le_trans (Nat.le_of_dvd nzp div) uv)

end Collatz.RestartStudy.SignedEnergy
