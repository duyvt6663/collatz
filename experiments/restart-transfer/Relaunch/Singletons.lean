import Relaunch.Tree
import Relaunch.BeyondSuffix

/-! Reachable singletons of the actual progression tree. -/
namespace Collatz.RestartStudy.Packet

/-- Starting with the first K multiples of three, follow either of the
    two nonempty children used in the definition of tree. -/
inductive Cell (K : ℕ) : ℕ → ℕ → ℕ → Prop
  | root (p : 0<K) : Cell K 3 3 K
  | odd {x s r : ℕ} (h : Cell K x s r) (p : 0<(r+1-(x+1)%2)/2) :
      Cell K ((3*(x+s*((x+1)%2))-1)/2) (3*s) ((r+1-(x+1)%2)/2)
  | even {x s r : ℕ} (h : Cell K x s r) (p : 0<(r+7-(8-x*s%8)%8)/8) :
      Cell K (9*(x+s*((8-x*s%8)%8))/8) (9*s) ((r+7-(8-x*s%8)%8)/8)

theorem Cell.advance {K x s : ℕ} (h : Cell K x s 1) (a : Allowed x) :
    Cell K (nextU x) ((if x%2=1 then 3 else 9)*s) 1 := by
  rcases a with u | u
  · have g := h.odd (by omega)
    rw [show (x+1)%2=0 by omega,mul_zero,add_zero] at g
    rw [nextU,if_pos u,if_pos u]
    exact g
  · have e : (8-x*s%8)%8=0 := by rw [Nat.mul_mod,u];simp
    have g := h.even (by omega)
    rw [e,mul_zero,add_zero] at g
    rw [nextU,if_neg (by omega),if_neg (by omega)]
    exact g

private theorem reachA {K : ℕ} (p : 0<K) (L : ℕ)
    (a : ∀ i<L, nextU^[i] (3*K)%2=1) :
    ∃ x t, Cell K x (3*3^L) (t+1) ∧
      nextU^[L] (3*K)=x+3*3^L*t := by
  induction L with
  | zero =>
    refine ⟨3,K-1,by rw [Nat.sub_add_cancel p];exact .root p,?_⟩
    simp;omega
  | succ l ih =>
    obtain ⟨x,t,c,f⟩ := ih (fun i h => a i (by omega))
    let s := 3*3^l
    have u := a l (by omega)
    rw [f] at u
    have odd : s%2=1 := by unfold s;rw [Nat.mul_mod,Nat.pow_mod];simp
    have low : (x+1)%2=t%2 := by
      change (x+s*t)%2=1 at u
      rw [Nat.add_mod,Nat.mul_mod,odd] at u
      omega
    have r := c.odd (by omega)
    rw [show (t+1+1-(x+1)%2)/2=t/2+1 by omega] at r
    rw [show 3*3^(l+1)=3*(3*3^l) by ring]
    refine ⟨_,t/2,r,?_⟩
    rw [Function.iterate_succ_apply',f,nextU,if_pos u,low]
    change (3*(x+s*t)-1)/2=(3*(x+s*(t%2))-1)/2+3*s*(t/2)
    rw [show s*t=s*(t%2)+2*(s*(t/2)) by
      conv_lhs => rw [←Nat.mod_add_div t 2]
      ring, mul_assoc 3 s]
    have pos : 0<x+s*(t%2) := by
      have d : (x+s*(t%2))%2=1 := by rw [Nat.add_mod,Nat.mul_mod,odd];omega
      omega
    omega

open private bits from Relaunch.Tree

private theorem reachB {K x s t : ℕ} (c : Cell K x s (t+1))
    (unit : s*s%8=1) (a : (x+s*t)%8=0) (l : t<8) :
    Cell K (9*(x+s*t)/8) (9*s) 1 := by
  have e := (bits unit).2 a
  rw [Nat.mod_eq_of_lt l] at e
  have g := c.even (by omega)
  rw [←e,show (t+1+7-t)/8=1 by omega] at g
  exact g

/-- Arbitrarily large reachable singleton cells on a single line with
    any prescribed low octal digits at the current input. -/
theorem singleton_at (N u bound : ℕ) :
    ∃ K x s, Cell K x s 1 ∧ bound<s ∧ 24*x=27+13*s ∧
      x ≡ u [MOD 8^N] := by
  obtain ⟨v,w,modu⟩ := Nat.chineseRemainder
    ((show Nat.Coprime 9 8 by decide).pow_right N) 0 u
  obtain ⟨h,rfl⟩ := Nat.modEq_zero_iff_dvd.mp w
  obtain ⟨m,z,eq⟩ := select_step 0 (3*N) (h+8^N*(bound+1))
  let L := 1+6*m
  let V := h + 8^N*(bound+1+z)
  have terminal : 1+13*3^L=8*V := by
    rw [pow_zero,one_mul,pow_add (2:ℕ),pow_mul (2:ℕ) 3 N] at eq
    change 1+13*3^L=8*(h+8^N*(bound+1))+8^N*8*z at eq
    rw [eq];unfold V;ring
  have multiple : 3 ∣ 1+13*2^L := by
    have e : (2:ℕ)^L%3=2 := by
      unfold L;rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6)];simp
    omega
  obtain ⟨K,p⟩ := multiple
  have init := exactA L 13
  rw [p] at init
  obtain ⟨x,t,c,f⟩ := reachA (K:=K) (by omega) L init.2
  have endA := f.symm.trans (init.1.trans terminal)
  have unit : 3*3^L*(3*3^L)%8=1 := by
    rw [show 3*3^L*(3*3^L)=9*9^L by rw [show (9:ℕ)=3*3 by decide,mul_pow];ring]
    rw [Nat.mul_mod,Nat.pow_mod];simp
  have low : t<8 := by
    by_contra! neg
    have r := Nat.mul_le_mul_left (3*3^L) neg
    have v : 0<(3:ℕ)^L := by positivity
    omega
  have reached := reachB c unit (by omega) low
  rw [endA,show 9*(8*V)/8=9*V by omega] at reached
  refine ⟨K,9*V,9*(3*3^L),reached,?_,by omega,?_⟩
  · have e := Nat.le_mul_of_pos_left (bound+1+z) (by positivity : 0<8^N)
    unfold V at terminal
    omega
  · unfold V
    rw [mul_add,mul_left_comm 9 (8^N)]
    unfold Nat.ModEq at modu ⊢
    simpa using modu

/-- Copy the first N octal residues of any input orbit. -/
theorem singleton_copy (N u bound : ℕ) :
    ∃ K x s, Cell K x s 1 ∧ bound<s ∧ 24*x=27+13*s ∧
      ∀ i<N, nextU^[i] x%8=nextU^[i] u%8 := by
  obtain ⟨K,x,s,c,l,e,h⟩ := singleton_at N u bound
  exact ⟨K,x,s,c,l,e,lowResidues h⟩

end Collatz.RestartStudy.Packet
