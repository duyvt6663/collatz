import Relaunch.Singletons

/-! The BA block may repeat arbitrarily often on an actual singleton.
    Even its valuation at two stays equal to three at each block boundary. -/
namespace Collatz.RestartStudy.Packet

def pairStep (x : ℕ) := nextU (nextU x)

theorem pair_rule {x : ℕ} (h : x%16=8) :
    x%8=0 ∧ nextU x%2=1 ∧ 16*pairStep x+8=27*x ∧ x<pairStep x := by
  unfold pairStep nextU
  split_ifs <;> omega

theorem Cell.pair {K x s : ℕ} (c : Cell K x s 1) (h : x%16=8) :
    Cell K (pairStep x) (27*s) 1 := by
  obtain ⟨b,a,_⟩ := pair_rule h
  have t := (c.advance (Or.inr b)).advance (Or.inl a)
  rw [if_pos a,if_neg (by omega : ¬x%2=1),←mul_assoc] at t
  exact t

private theorem long_pair {x w : ℕ} (R : ℕ)
    (e : 11*x=8+16^R*w) (h : w%4=2) :
    (∀ i<R, pairStep^[i] x%16=8) ∧ pairStep^[R] x%4=2 := by
  induction R generalizing x w with
  | zero =>
    rw [pow_zero,one_mul] at e
    rw [Function.iterate_zero_apply]
    refine ⟨by intros;omega,?_⟩
    have r := congrArg (fun z => z%4) e
    rw [Nat.mul_mod,Nat.add_mod,h] at r
    rcases (show x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 by omega) with q|q|q|q <;>
      rw [q] at r <;> first | exact q | norm_num at r
  | succ n ih =>
    rw [pow_succ',mul_assoc] at e
    have a : x%16=8 := by omega
    have t := (pair_rule a).2.2.1
    have u : 11*pairStep x=8+16^n*(27*w) := by
      rw [show 16^n*(27*w)=27*(16^n*w) by ring];omega
    have r := ih u (by omega)
    constructor
    · rintro (_|i) l
      · exact a
      · rw [Function.iterate_succ_apply];exact r.1 i (by omega)
    · rw [Function.iterate_succ_apply];exact r.2

/-- These are terminal chains, with R instances of BA and a forbidden
    next input. The only unbounded parameter is the choice of a new root. -/
theorem pair_cells (R bound : ℕ) :
    ∃ K x s, Cell K x s 1 ∧ bound<s ∧ 24*x=27+13*s ∧
      (∀ i<R, pairStep^[i] x%16=8) ∧ pairStep^[R] x%4=2 := by
  have cop := (show Nat.Coprime 11 2 by decide).pow_right (4*R+2)
  obtain ⟨v,h,l⟩ := Nat.chineseRemainder cop 0 (8+16^R*2)
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp h
  obtain ⟨K,x,s,c,p,e,g⟩ := singleton_at (4*R+2) u bound
  have div : 2^(4*R+2) ∣ 8^(4*R+2) := pow_dvd_pow_of_dvd (by decide) _
  have r := ((g.of_dvd div).mul_left 11).trans l
  rw [pow_add,pow_mul (2:ℕ) 4 R] at r
  change 11*x ≡ 8+16^R*2 [MOD 16^R*4] at r
  have le : 8+16^R*2 ≤ 11*x := by
    have nz : 0<16^R := by positivity
    cases R with
    | zero => omega
    | succ R =>
      have : 16≤(16:ℕ)^(R+1) := Nat.le_self_pow (by omega) _
      exact Nat.le_trans (Nat.le_of_eq (Nat.mod_eq_of_lt (by omega :
        8+16^(R+1)*2 < 16^(R+1)*4)).symm) (by
          unfold Nat.ModEq at r;rw [←r];exact Nat.mod_le _ _)
  obtain ⟨j,t⟩ := (Nat.modEq_iff_dvd' le).mp r.symm
  refine ⟨K,x,s,c,p,e,long_pair (w:=2+4*j) R ?_ (by omega)⟩
  rw [mul_add,←mul_assoc (16^R) 4]
  omega

/-- Along a BA chain the boundary coordinates lie on distinct lines. -/
theorem pair_lines {K x s R : ℕ} (c : Cell K x s 1) (e : 24*x=27+13*s)
    (rows : ∀ i<R, pairStep^[i] x%16=8) (i : ℕ) (le : i≤R) :
    Cell K (pairStep^[i] x) (27^i*s) 1 ∧
    264*16^i*pairStep^[i] x=192*16^i+105*27^i+143*(27^i*s) := by
  induction i with
  | zero => simp [c];omega
  | succ i ih =>
    obtain ⟨g,f⟩ := ih (by omega)
    have o := rows i le
    have a := (pair_rule o).2.2.1
    rw [Function.iterate_succ_apply',pow_succ' 27,pow_succ' 16,mul_assoc 27]
    refine ⟨g.pair o,?_⟩
    zify at f a ⊢
    linear_combination 27*f+264*(16:ℤ)^i*a

end Collatz.RestartStudy.Packet
