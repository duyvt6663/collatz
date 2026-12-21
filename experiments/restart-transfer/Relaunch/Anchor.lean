import Relaunch.Counts

/-! Recover an earlier state from a later one using just two row counts. -/
namespace Collatz.RestartStudy.Packet

theorem products (w : ℕ → Bool) (n : ℕ) :
    ∃ a b : ℕ, n=a+b ∧
      Mul w n = 3^a*9^b ∧ Den w n = 2^a*8^b := by
  induction n with
  | zero => exact ⟨0,0,rfl,by simp [Mul],by simp [Den]⟩
  | succ n ih =>
    obtain ⟨a,b,r,m,d⟩ := ih
    rw [Mul,Den,m,d]
    cases z : w n
    · exact ⟨a,b+1,by omega,by simp [factor,pow_succ,mul_assoc],
        by simp [width,pow_succ,mul_assoc]⟩
    · exact ⟨a+1,b,by omega,by simp [factor,pow_succ];ring,
        by simp [width,pow_succ];ring⟩

/-- Both rounding identities hold. The implied bound on the
    multiplier excludes pairs that would already go below K. -/
theorem anchor {u y K n : ℕ} (p : 0<K) (start : K<u) (h : Lasts n u)
    (endpt : nextU^[n] u=y) :
    ∃ a b : ℕ, n=a+b ∧
      let M := 3^a*9^b
      let W := 2^a*8^b
      M*K≤W*(y-1) ∧ (W*(y-1))/M+1=u ∧ (W*y+(M-1))/M=u := by
  let x (i : ℕ) := nextU^[i] u
  let w (i : ℕ) := decide (x i%2=1)
  have path (i : ℕ) (l : i<n) :
      Allowed (x i) ∧ (w i=decide (x i%2=1)) ∧ nextU (x i)=x (i+1) :=
    ⟨h i l,rfl,(Function.iterate_succ_apply' _ i u).symm⟩
  have start' : x 0=u := rfl
  have last : x n=y := endpt
  obtain ⟨high,lo,hi,_⟩ := growth_full (by rw [start'];omega : 2≤x 0) path
  rw [last] at high
  rw [last,start'] at lo hi
  obtain ⟨a,b,len,f,g⟩ := products w n
  refine ⟨a,b,len,?_⟩
  dsimp only
  rw [←f,←g]
  have pos := Mul_pos w n
  have pw := Den_pos w n
  have sub : Den w n*y=Den w n*(y-1)+Den w n := by
    rw [←Nat.mul_succ,show (y-1).succ=y by omega]
  have rem : Mul w n*u=Mul w n*(u-1)+Mul w n := by
    rw [←Nat.mul_succ,show (u-1).succ=u by omega]
  have upper (A t : ℕ) (l : A<Mul w n*t) : A/Mul w n<t :=
    (Nat.div_lt_iff_lt_mul pos).mpr (by rwa [Nat.mul_comm t])
  have lower (A t : ℕ) (l : Mul w n*t≤A) : t≤A/Mul w n :=
    (Nat.le_div_iff_mul_le pos).mpr (by rwa [Nat.mul_comm t])
  refine ⟨(Nat.mul_le_mul_left _ (show K≤u-1 by omega)).trans lo,?_,?_⟩
  · have l := lower _ _ lo
    have r := upper (Den w n*(y-1)) u (by omega)
    omega
  · have l := lower (Den w n*y+(Mul w n-1)) u (by omega)
    have r := upper (Den w n*y+(Mul w n-1)) (u+1) (by rw [Nat.mul_succ];omega)
    omega

end Collatz.RestartStudy.Packet
