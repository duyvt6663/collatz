import Relaunch.BeyondWindow

/-! Prescribing finitely many rows *after* the earlier restart windows. -/
namespace Collatz.RestartStudy
open private periods preserve from Relaunch.TailChoice

private theorem matchBoth (e b B s N h : ℕ) (base : b%27=13) (pos : 0<s) :
    ∃ L z k, B≤L ∧ 1+39*2^L=b+27*3^e*z ∧ 1+39*3^L=8^s*(h+8^N*k) := by
  let j := 3*(s+N)-3
  have e3 : j+3=3*(s+N) := by unfold j;omega
  obtain ⟨a,w,bound,ha⟩ := ternary_target e b B base
  obtain ⟨c,t,hc⟩ := select_step 0 j (8^(s-1)*h)
  have shift : (2:ℕ)^(j+3)=8^s*8^N := by
    rw [e3,pow_mul,pow_add];rfl
  have eq : 1+39*3^(6*c)=8^s*(h+8^N*t) := by
    rw [pow_zero,one_mul,pow_add 3 1,pow_one,shift,←mul_assoc 8,←pow_succ' 8 (s-1),
      show s-1+1=s by omega] at hc
    rw [show 39=13*3 by decide,mul_assoc,hc];ring
  obtain ⟨n,u,v,g,l⟩ := periods e j a c
  obtain ⟨d,_,dh⟩ := ternary_stride e
  obtain ⟨f,fh⟩ := preserve _ _ _ u dh
  obtain ⟨i,_,ih⟩ := stride j
  obtain ⟨r,rh⟩ := preserve _ _ _ v ih
  refine ⟨6*n,w+13*2^(6*a)*f,t+39*3^(6*c)*r,by omega,?_,?_⟩
  · rw [g,mul_add,pow_add 2 (6*a),←mul_assoc 6,pow_mul 2 (6*3^e),fh,
       mul_add (27*3^e),←add_assoc,←ha]
    ring
  · rw [shift] at rh
    rw [l,mul_add,pow_add 3 (6*c),←mul_assoc 6,pow_mul 3 (6*2^j),rh,
      mul_add (8^N),←add_assoc h,mul_add (8^s),←eq]
    ring

private theorem eightShift (n : ℕ) (x k : ℕ) :
    ∀ i<n, nextU^[i] (x+8^n*k)%8=nextU^[i] x%8 := by
  induction n generalizing x k with
  | zero => intros;omega
  | succ n ih =>
    have add : x+8^(n+1)*k=x+8*(8^n*k) := by ring
    rintro (_|i) l
    · rw [Function.iterate_zero_apply,Function.iterate_zero_apply,add];omega
    · have h : ∃ r, nextU (x+8^(n+1)*k)=nextU x+8^n*r := by
        rw [add,nextU,nextU]
        by_cases o : x%2=1
        · refine ⟨12*k,?_⟩
          rw [show 8^n*(12*k)=12*(8^n*k) by ring]
          split_ifs <;> omega
        · refine ⟨9*k,?_⟩
          rw [show 8^n*(9*k)=9*(8^n*k) by ring]
          split_ifs <;> omega
      obtain ⟨r,f⟩ := h
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,f]
      exact ih _ _ _ (by omega)

theorem lowResidues {x y n : ℕ} (h : x ≡ y [MOD 8^n]) :
    ∀ i<n, nextU^[i] x%8=nextU^[i] y%8 := by
  intro i l
  have a := eightShift n (x%8^n) (x/8^n) i l
  have b := eightShift n (y%8^n) (y/8^n) i l
  rw [Nat.mod_add_div] at a b
  unfold Nat.ModEq at h
  rw [a,b,h]

/-- After the long A run and s Bs, prescribe the next N input residues
    modulo eight by copying the first N inputs of any y. -/
theorem Restart.copy {p q : Path} {d : ℕ} (r : Restart p q d)
    (B s N y : ℕ) (pos : 3≤s) :
    ∃ u L, B≤L ∧ ReadsTo p u d ∧ PastWindows p u d L ∧
      (∀ i<L, nextU^[d+1+i] u%2=1) ∧
      (∀ i<s, nextU^[d+1+L+i] u%8=0) ∧
      ∀ i<N, nextU^[d+1+L+s+i] u%8=nextU^[i] y%8 := by
  obtain ⟨m,c,h⟩ := r.link
  have base : (p.node d).base%27=13 := by
    have a := h.base 0
    rw [q.start,add_zero] at a
    change (p.node d).base=13+27*c 0 at a
    omega
  obtain ⟨v,w,l⟩ := Nat.chineseRemainder ((show Nat.Coprime 9 8 by decide).pow s N) 0 y
  obtain ⟨f,rfl⟩ := Nat.modEq_zero_iff_dvd.mp w
  obtain ⟨L,z,k,hL,pre,t⟩ := matchBoth (ternaryTime p d) _ (B+3^ternaryTime p d)
    s N f base (by omega)
  obtain ⟨u,e,g,b,j⟩ := p.through d z
  unfold val at g
  rw [trit_scale,←pre] at g
  have a : ReadsTo p u d := ⟨e,b,j⟩
  have start : nextU^[d+1+L] u=8^s*(f+8^N*k) := by
    rw [Nat.add_comm (d+1),Function.iterate_add_apply,g,(exactA L 39).1,t]
  have endrow : nextU^[d+1+L+s] u ≡ y [MOD 8^N] := by
    rw [Nat.add_comm (d+1+L),Function.iterate_add_apply,start,(exactB s _).1,
      mul_add,mul_left_comm (9^s) (8^N)]
    unfold Nat.ModEq at l ⊢
    simpa using l
  refine ⟨u,L,le_trans (Nat.le_add_right _ _) hL,a,
    a.past g (le_trans (Nat.le_add_left _ _) hL),?_,?_,?_⟩
  · intro i lt
    rw [Nat.add_comm (d+1),Function.iterate_add_apply,g]
    exact (exactA L 39).2 i lt
  · intro i lt
    rw [Nat.add_comm (d+1+L),Function.iterate_add_apply,start]
    exact (exactB s _).2 i lt
  · intro i lt
    rw [Nat.add_comm (d+1+L+s),Function.iterate_add_apply]
    exact lowResidues endrow i lt

end Collatz.RestartStudy
