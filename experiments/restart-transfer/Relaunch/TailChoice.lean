import Relaunch.SelectA
import Relaunch.Window

/-! Exact control of the exponent in an A run using powers of two and three. -/
namespace Collatz.RestartStudy

theorem ternary_stride (e : ℕ) : ∃ t : ℕ, t%3=1 ∧ 2^(6*3^e)=1+9*3^e*t := by
  induction e with
  | zero => exact ⟨7,by decide,by decide⟩
  | succ e ih =>
    obtain ⟨t,r,h⟩ := ih
    let k := 3^e*t
    refine ⟨t*(1+3*(3*k+9*k^2)),?_,?_⟩
    · rw [Nat.mul_mod,r]
      have f : (1+3*(3*k+9*k^2))%3=1 := by omega
      rw [f]
    rw [pow_succ 3 e,←mul_assoc,pow_mul,h]
    unfold k
    ring

private theorem ternary_inc (e n X z : ℕ)
    (h : 1+39*2^(6*n)=X+27*3^e*z) :
    ∃ w, 1+39*2^(6*(n+3^e))=X+27*3^e*w ∧ w%3=(z+1)%3 := by
  obtain ⟨t,r,p⟩ := ternary_stride e
  refine ⟨z+13*2^(6*n)*t,?_,?_⟩
  · rw [mul_add,pow_add,p,mul_add (27*3^e),←add_assoc,←h]
    ring
  have f : (2:ℕ)^(6*n)%3=1 := by rw [pow_mul,Nat.pow_mod];simp
  have g : 13*2^(6*n)*t%3=1 := by
    rw [Nat.mul_mod, Nat.mul_mod 13, f,r]
  omega

theorem ternary_target (e X B : ℕ) (l : X%27=13) :
    ∃ n z : ℕ, B≤n ∧ 1+39*2^(6*n)=X+27*3^e*z := by
  induction e with
  | zero =>
    let n := B+X
    have g : X ≤ 1+39*2^(6*n) := by
      have a := (Nat.lt_two_pow_self (n:=X)).trans_le
        (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold n;omega : X≤6*n))
      omega
    have low : (2:ℕ)^(6*n)%9=1 := by rw [pow_mul,Nat.pow_mod];simp
    refine ⟨n,(1+39*2^(6*n)-X)/27,by unfold n;omega,?_⟩
    norm_num;omega
  | succ e ih =>
    obtain ⟨n,z,b,h⟩ := ih
    have pick (j w : ℕ) (f : 1+39*2^(6*j)=X+27*3^e*w) (lb : B≤j) (r : w%3=0) :
        ∃ a c : ℕ, B≤a ∧ 1+39*2^(6*a)=X+27*3^(e+1)*c := by
      refine ⟨j,w/3,lb,?_⟩
      rw [pow_succ,←mul_assoc,mul_assoc (27*3^e),show 3*(w/3)=w by omega]
      exact f
    by_cases a : z%3=0
    · exact pick n z h b a
    obtain ⟨w,m,u⟩ := ternary_inc e n X z h
    by_cases v : w%3=0
    · exact pick _ _ m (b.trans (Nat.le_add_right _ _)) v
    obtain ⟨w',m',u'⟩ := ternary_inc e _ X w m
    exact pick _ _ m' ((b.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)) (by omega)

private theorem periods (e k a b : ℕ) :
    ∃ n u v : ℕ, n=a+3^e*u ∧ n=b+2^k*v := by
  obtain ⟨n,r,s⟩ := Nat.chineseRemainder ((show Nat.Coprime 3 2 by decide).pow e k) a b
  let m := n+(a+b)*(3^e*2^k)
  have bound : a+b≤m := by
    have := Nat.le_mul_of_pos_right (a+b) (by positivity : 0<3^e*2^k)
    unfold m;omega
  have l : m ≡ a [MOD 3^e] := by
    apply Nat.ModEq.trans _ r
    unfold m
    rw [show (a+b)*(3^e*2^k)=(a+b)*2^k*3^e by ring]
    unfold Nat.ModEq
    simp
  have h : m ≡ b [MOD 2^k] := by
    apply Nat.ModEq.trans _ s
    unfold m Nat.ModEq
    rw [←mul_assoc]
    simp
  obtain ⟨u,w⟩ := (Nat.modEq_iff_dvd' (by omega : a≤m)).mp l.symm
  obtain ⟨v,w'⟩ := (Nat.modEq_iff_dvd' (by omega : b≤m)).mp h.symm
  exact ⟨m,u,v,by omega,by omega⟩

private theorem preserve (d c t n : ℕ) (eq : c=1+d*t) :
    ∃ k, c^n=1+d*k := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k+t+d*k*t,?_⟩
    rw [pow_succ,h,eq]
    ring

/-- Pick the length of an A run to match an arbitrary restart modulus
    and to end the following B run at valuation exactly one. -/
theorem tail_choice (e X B s : ℕ) (base : X%27=13) (pos : 0<s) :
    ∃ L z k, B≤L ∧ 1+39*2^L=X+27*3^e*z ∧
      1+39*3^L=8^s*(2+4*k) := by
  obtain ⟨a,w,bound,ha⟩ := ternary_target e X B base
  obtain ⟨b,t,hb⟩ := select_step 0 (3*s-1) (2^(3*s-2))
  have eq : 1+39*3^(6*b)=8^s*(2+4*t) := by
    rw [pow_zero,one_mul,pow_add 3 1,pow_one,show 3*s-1+3=3*s+2 by omega,pow_add 2 (3*s),
      show 8*2^(3*s-2)=2^(3*s+1) by
        rw [show (8:ℕ)=2^3 by decide,←pow_add,show 3+(3*s-2)=3*s+1 by omega],
      pow_succ 2 (3*s),pow_mul 2 3 s,show (2:ℕ)^3=8 by decide] at hb
    rw [show 39=13*3 by decide,mul_assoc, hb];ring
  obtain ⟨n,u,v,g,j⟩ := periods e (3*s-1) a b
  obtain ⟨d,_,dh⟩ := ternary_stride e
  obtain ⟨f,fh⟩ := preserve _ _ _ u dh
  obtain ⟨i,_,ih⟩ := stride (3*s-1)
  obtain ⟨l,lh⟩ := preserve _ _ _ v ih
  refine ⟨6*n,w+13*2^(6*a)*f,t+39*3^(6*b)*l,by omega,?_,?_⟩
  · rw [g,mul_add,pow_add 2 (6*a),←mul_assoc 6,pow_mul 2 (6*3^e),fh,
       mul_add (27*3^e),←add_assoc,←ha]
    ring
  · rw [show 3*s-1+3=3*s+2 by omega,pow_add 2 (3*s),pow_mul 2 3 s,
      show (2:ℕ)^3=8 by decide] at lh
    rw [j,mul_add,pow_add 3 (6*b),←mul_assoc 6,pow_mul 3 (6*2^(3*s-1)),lh,
      mul_add 4,←add_assoc 2,mul_add (8^s),←eq]
    ring

end Collatz.RestartStudy
