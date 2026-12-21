import Relaunch.Restart

/-! At a BA restart, a change of scale contributes a bounded integer carry. -/
namespace Collatz.RestartStudy

structure Link (p q : Path) (d m : ℕ) (c : ℕ → ℕ) : Prop where
  pos : 0 < m
  lt : ∀ i, c i < m
  scale : ∀ i, (p.node (d+i)).scale=m*(q.node i).scale
  base : ∀ i, (p.node (d+i)).base=(q.node i).base+(q.node i).scale*c i
  balance : ∀ i, width (q.kind i)*c (i+1)+q.digit i=c i+m*p.digit (d+i)

private theorem seed {p q : Path} {d : ℕ} (r : Restart p q d) :
    ∃ m k : ℕ, (p.node d).scale=m*(q.node 0).scale ∧
      (p.node d).base=(q.node 0).base+(q.node 0).scale*k := by
  rw [q.start]
  rcases r.2 with z|⟨i,z,a,b⟩
  · rw [z,p.start]
    exact ⟨1,0,by decide,by decide⟩
  rw [z]
  have u := p.move i
  have v := p.move (i+1)
  rw [a] at u
  rw [b] at v
  simp only [Edge,Bool.false_eq_true,if_false,if_true,val] at u v
  have w := v.2.2
  rw [u.2.1, Nat.mul_assoc 9] at w
  refine ⟨(p.node i).scale,(p.node (i+2)).base/27,?_,?_⟩
  · change (p.node (i+1+1)).scale=_*27
    rw [v.2.1,u.2.1];omega
  · change (p.node (i+1+1)).base=13+27*((p.node (i+1+1)).base/27)
    have := u.2.2
    omega

private theorem next_carry {x y z w : Node} {a : Bool} {h k m s : ℕ}
    (e : Edge x y a h) (f : Edge z w a k) (g : Good z)
    (scale : x.scale=m*z.scale) (base : x.base=z.base+z.scale*s) :
    let t := (s+m*h)/width a
    y.scale=m*w.scale ∧ y.base=w.base+w.scale*t ∧ width a*t+k=s+m*h := by
  have q : val x h=val z (s+m*h) := by
    unfold val
    rw [base,scale]
    ring
  have cp : Nat.Coprime z.scale 2 :=
    Nat.coprime_two_right.mpr ⟨z.scale/2,by have := g.2.2;omega⟩
  have cop : Nat.Coprime (width a) z.scale := by
    cases a
    · exact (cp.pow_right 3).symm
    · exact cp.symm
  have low : val z (s+m*h) ≡ val z k [MOD width a] := by
    rw [←q]
    unfold Nat.ModEq
    cases a <;> simp only [Edge,width,Bool.false_eq_true,if_true,if_false] at e f ⊢ <;> omega
  have rem : (s+m*h)%width a=k := by
    have t := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' z.base low)
    unfold Nat.ModEq at t
    exact t.trans (Nat.mod_eq_of_lt f.1)
  refine ⟨?_,?_,?_⟩
  · cases a <;> simp only [Edge,Bool.false_eq_true,if_true,if_false] at e f <;>
      rw [e.2.1,f.2.1,scale] <;> ring
  · have t := (f.step ((s+m*h)/width a)).2
    rw [←rem,Nat.mod_add_div,←q] at t
    have u := (e.step 0).2
    simp only [Nat.mul_zero,Nat.add_zero] at u
    exact u.symm.trans t
  · rw [Nat.add_comm,←rem,Nat.mod_add_div]

theorem Restart.link {p q : Path} {d : ℕ} (r : Restart p q d) :
    ∃ m c, Link p q d m c := by
  obtain ⟨m,k,hs,hb⟩ := seed r
  let c : ℕ → ℕ := Nat.rec k (fun i a => (a+m*p.digit (d+i))/width (q.kind i))
  have step (i : ℕ) (si : (p.node (d+i)).scale=m*(q.node i).scale)
      (bi : (p.node (d+i)).base=(q.node i).base+(q.node i).scale*c i) :
      (p.node (d+(i+1))).scale=m*(q.node (i+1)).scale ∧
      (p.node (d+(i+1))).base=(q.node (i+1)).base+(q.node (i+1)).scale*c (i+1) ∧
      width (q.kind i)*c (i+1)+q.digit i=c i+m*p.digit (d+i) := by
    have e := p.move (d+i)
    rw [r.1 i] at e
    exact next_carry e (q.move i) (q.good i) si bi
  have keep (i : ℕ) : (p.node (d+i)).scale=m*(q.node i).scale ∧
      (p.node (d+i)).base=(q.node i).base+(q.node i).scale*c i := by
    induction i with
    | zero => exact ⟨hs,hb⟩
    | succ i h =>
      have t := step i h.1 h.2
      exact ⟨t.1,t.2.1⟩
  have bound (i : ℕ) : c i < m := by
    have h := (p.good (d+i)).2.1
    rw [(keep i).1,(keep i).2,Nat.mul_comm m] at h
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_left _ _) h)
  exact ⟨m,c,⟨Nat.zero_lt_of_lt (bound 0),bound,fun i => (keep i).1,
    fun i => (keep i).2,fun i => (step i (keep i).1 (keep i).2).2.2⟩⟩

end Collatz.RestartStudy
