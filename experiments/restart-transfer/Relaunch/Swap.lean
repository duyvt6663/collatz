import Relaunch.TwoDirections

/-! An adjacent AB / BA interchange between otherwise matched contexts. -/
namespace Collatz.RestartStudy.Weighted

/-- An exact ordering test modulo 16. -/
private theorem residues16 (n : ℕ) :
    3^n%16≠15 ∧ (3^n%16=1 → 4 ∣ n) := by
  have h := (show 3^4 ≡ 1 [MOD 16] by decide).pow (n/4)
  rw [←pow_mul,one_pow] at h
  have h' := h.mul_left (3^(n%4))
  rw [←pow_add,Nat.mod_add_div,mul_one] at h'
  unfold Nat.ModEq at h'
  rw [h']
  have : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases this with e|e|e|e <;> rw [e] <;> norm_num
  omega

/-- The only powers of 3 congruent to 1 modulo 16·2^h
    have exponents divisible by 4·2^h. -/
private theorem order_three (h n : ℕ) (d : 16*2^h ∣ 3^n-1) : 4*2^h ∣ n := by
  have four (h n : ℕ) (d : 16*2^h ∣ 3^n-1) : 4 ∣ n := by
    have p : 1≤3^n := Nat.one_le_pow _ _ (by decide)
    have r := (Nat.modEq_iff_dvd' p).mpr ((dvd_mul_right 16 (2^h)).trans d)
    exact (residues16 n).2 (show 3^n%16=1 from r.symm)
  induction h generalizing n with
  | zero => simpa using four 0 n d
  | succ h ih =>
    obtain ⟨k,rfl⟩ := four (h+1) n d
    let y := 3^(2*k)
    have eq : 3^(4*k)=y*y := by
      unfold y
      rw [←pow_add,show 2*k+2*k=4*k by omega]
    have ym : y%8=1 := by
      have ax := (show 3^2 ≡ 1 [MOD 8] by decide).pow k
      rw [←pow_mul,one_pow] at ax
      exact ax
    let v := (y+1)/2
    have cp : Nat.Coprime (16*2^h) v := by
      have hv : Nat.Coprime 2 v := Nat.coprime_two_left.mpr ⟨v/2,by unfold v;omega⟩
      exact (hv.pow_left 4).mul_left (hv.pow_left h)
    have eqv : y*y-1=2*(v*(y-1)) := by
      rw [←Nat.mul_assoc,show 2*v=y+1 by unfold v;omega]
      have y1 : 1≤y := Nat.one_le_pow _ _ (by decide)
      have y2 : 1≤y*y := Nat.mul_pos y1 y1
      apply Nat.add_right_cancel (m:=1)
      rw [Nat.sub_add_cancel y2,Nat.mul_sub,Nat.mul_one]
      have y3 : y+1≤(y+1)*y := Nat.le_mul_of_pos_right _ y1
      rw [Nat.add_mul,one_mul] at y3 ⊢
      omega
    rw [eq,eqv,pow_succ,←Nat.mul_assoc,Nat.mul_comm (16*2^h)] at d
    have t : 16*2^h ∣ y-1 :=
      cp.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d)
    have j := ih (2*k) t
    rw [pow_succ,←Nat.mul_assoc,show 4*k=2*k*2 by omega]
    exact mul_dvd_mul_right j _

/-- At site a take row v then its opposite; at b reverse the two rows. -/
structure SwapAt (u a b : ℕ) (v : Bool) : Prop where
  a0 : ahead u a 0=v
  a1 : ahead u a 1=(!v)
  b0 : ahead u b 0=(!v)
  b1 : ahead u b 1=v

private theorem couple {u i : ℕ} {v : Bool} (s : Survives u)
    (a0 : ahead u i 0=v) (a1 : ahead u i 1=(!v)) :
    16*point u (i+2)+(if v then 9 else 8)=27*point u i := by
  have x := s i
  have y := s (i+1)
  unfold Allowed at x y
  simp only [ahead,point,Nat.add_zero,Function.iterate_succ_apply'] at a0 a1 y ⊢
  have aux (z : ℕ) (x : Allowed z) (y : Allowed (nextU z))
      (a0 : decide (z%2=1)=v) (a1 : decide (nextU z%2=1)=(!v)) :
      16*nextU (nextU z)+(if v then 9 else 8)=27*z := by
    unfold Allowed at x y
    cases v <;> simp only [Bool.not_false,Bool.not_true,decide_eq_true_eq,
    decide_eq_false_iff_not,if_true,Bool.false_eq_true,if_false] at a0 a1 ⊢ <;>
      unfold nextU at y a1 ⊢ <;> split_ifs at y a1 ⊢ <;> omega
  exact aux _ x y a0 a1

/-- The full future width gives a signed congruence on the back-matched gap.
    The earlier order AB yields +1 and BA yields −1. -/
theorem SwapAt.exact {u a b r h : ℕ} {v : Bool} (w : SwapAt u a b v)
    (s : Survives u) (pos : 2≤u) (lt : a<b)
    (back : Match 1 r (behind u a) (behind u b)) (ra : r≤a)
    (fwd : Match 2 h (ahead u (a+2)) (ahead u (b+2))) :
    ∃ k : ℕ, 0<k ∧ Odd k ∧ point u b-point u a=3^r*k ∧
      (if v then 16*2^h ∣ 3^(r+3)*k+1 else 16*2^h ∣ 3^(r+3)*k-1) := by
  have path : Legal u (b+2+h) := fun i _ => s i
  obtain ⟨k,he⟩ := back.threes path (by omega) (by omega) ra (by omega)
  have g := point_strict path pos lt (by omega)
  have gt := point_strict path pos (show a+2<b+2 by omega) (by omega)
  have kp : 0<k := by
    by_contra! bad
    rw [show k=0 by omega,mul_zero] at he
    omega
  have x := couple s w.a0 w.a1
  have y := couple s w.b0 (by simpa using w.b1)
  have dv := Nat.mul_dvd_mul_left 16 (fwd.twos path (by omega) le_rfl)
  have eq : 16*(point u (b+2)-point u (a+2))=
      if v then 3^(r+3)*k+1 else 3^(r+3)*k-1 := by
    rw [pow_add,Nat.mul_comm (3^r),Nat.mul_assoc,←he]
    cases v <;> simp at x y ⊢ <;> omega
  have odd : Odd k := by
    have eq' := eq
    rw [Nat.mul_comm (3^(r+3)) k] at eq'
    by_cases e : k%2=1
    · exact ⟨k/2,by omega⟩
    have hh : k*(3^(r+3))%2=0 := by rw [Nat.mul_mod,show k%2=0 by omega,zero_mul];rfl
    cases v <;> simp at eq' <;> omega
  refine ⟨k,kp,odd,he,?_⟩
  rw [eq] at dv
  cases v <;> simpa using dv


/-- If the quotient of the state gap by the common ternary scale
    is a power of 3, BA must come first and the entire subsequent
    matched width divides a quarter of the adjusted exponent. -/
theorem SwapAt.power_order {u a b r h j : ℕ} {v : Bool} (w : SwapAt u a b v)
    (s : Survives u) (pos : 2≤u) (lt : a<b)
    (back : Match 1 r (behind u a) (behind u b)) (ra : r≤a)
    (fwd : Match 2 h (ahead u (a+2)) (ahead u (b+2)))
    (gap : point u b-point u a=3^r*3^j) :
    v=false ∧ 4*2^h ∣ r+3+j := by
  obtain ⟨k,_,_,e,d⟩ := w.exact s pos lt back ra fwd
  have eq : k=3^j := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^r) (e.symm.trans gap)
  rw [eq,←pow_add] at d
  cases v
  · exact ⟨rfl,order_three h _ d⟩
  · change 16*2^h ∣ 3^(r+3+j)+1 at d
    have hd := (dvd_mul_right 16 (2^h)).trans d
    have := (residues16 (r+3+j)).1
    omega

end Collatz.RestartStudy.Weighted
