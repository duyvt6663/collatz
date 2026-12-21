import Relaunch.Window

/-! How the final jump dates of different restarts must fit together. -/
namespace Collatz.RestartStudy

/-- The restart at offset d has scale multiplier m and its last jump
    occurs at physical edge t. -/
def Terminal (p : Path) (d m t : ℕ) : Prop :=
  ∃ q c j, Restart p q d ∧ Link p q d m c ∧ t=d+j ∧ LastHit q j

variable {p q z : Path} {d e g m n k t v u : ℕ} {c h : ℕ → ℕ}

theorem Link.terminal (l : Link p q d m c) (r : Restart p q d)
    (a : Reads p u) (s : Survives u) (hu : u%18=9) :
    ∃ t, Terminal p d m t := by
  obtain ⟨j,_,_,_,fin⟩ := l.two_dates a s hu
  rcases fin with y|y <;> exact ⟨_,q,c,_,r,l,rfl,y⟩

private theorem scale_rise (p : Path) (i : ℕ) :
    3*(p.node i).scale ≤ (p.node (i+1)).scale := by
  have a := p.move i
  unfold Edge at a
  split at a <;> omega

/-- Any two distinct launches, even with other launches in between.
    A scale ratio below 81 is possible only for the intervening word BA. -/
theorem Link.launch_gap (l : Link p q d m c) (r : Restart p q d)
    (y : Link p z e n h) (w : Restart p z e) (lt : d<e) :
    27*m ≤ n ∧ (81*m ≤ n ∨
      (e=d+2 ∧ p.kind d=false ∧ p.kind (d+1)=true)) := by
  have x := l.scale 0
  rw [q.start,Nat.add_zero] at x
  change (p.node d).scale=m*27 at x
  have b := y.scale 0
  rw [z.start,Nat.add_zero] at b
  change (p.node e).scale=n*27 at b
  rcases w.2 with t|⟨i,rfl,ev,od⟩
  · omega
  have di : d ≤ i := by
    by_contra! bad
    rcases r.2 with f|⟨j,f,_,o⟩
    · omega
    rw [show i=j+1 by omega,o] at ev
    contradiction
  have u := p.move i
  have v := p.move (i+1)
  rw [show i+2=i+1+1 by omega] at b
  simp only [Edge,ev,od,Bool.false_eq_true,if_false,if_true] at u v
  have a : (p.node i).scale=n := by omega
  rcases eq_or_lt_of_le di with f|f
  · subst i
    exact ⟨by omega,.inr ⟨rfl,ev,od⟩⟩
  · have mono : Monotone (fun j => (p.node j).scale) :=
      monotone_nat_of_le_succ (fun i => by have := scale_rise p i;omega)
    have w' : (p.node (d+1)).scale ≤ (p.node i).scale := mono f
    have := scale_rise p d
    exact ⟨by omega,.inl (by omega)⟩

/-- Any jump at or after the later crossing would exceed the earlier
    reading's upper cutoff. Only scale order and the crossing are used. -/
theorem Path.past_cutoff (p : Path) (hi : 13≤nextU u)
    (gap : 27*m≤n) (cross : 12*(n*(nextU u-1)) < cost p (v+1))
    (le : v≤t) : 21*(m*nextU u) < cost p t := by
  have a := Nat.mul_le_mul_right (nextU u) gap
  rw [Nat.mul_assoc] at a
  have b := Nat.mul_le_mul_left n (show 11*nextU u ≤ 12*(nextU u-1) by omega)
  rw [Nat.mul_left_comm n 11,Nat.mul_left_comm n 12] at b
  have := (p.cost_step v).2
  have := p.cost_mono le
  omega

private theorem Terminal.cross (f : Terminal p d m t)
    (a : Reads p u) (s : Survives u) (hu : u%18=9) :
    12*(m*(nextU u-1)) < cost p (t+1) := by
  obtain ⟨q,c,j,_,l,rfl,g⟩ := f
  obtain ⟨i,_,past,hit,_⟩ := l.two_dates a s hu
  have ij : i≤j := le_of_not_gt (fun h => hit (g.2 i h))
  exact past.trans_le (p.cost_mono (by omega))

theorem Terminal.upper (f : Terminal p d m t)
    (a : Reads p u) (s : Survives u) (hu : u%18=9) :
    cost p t ≤ 21*(m*nextU u) := by
  obtain ⟨q,c,j,_,l,rfl,g⟩ := f
  by_contra! bad
  exact g.1 ((l.test a s hu j (by omega)).2 bad)

theorem Terminal.spacing (x : Terminal p d m t) (y : Terminal p e n v) (lt : d<e) :
    27*m ≤ n ∧ (81*m ≤ n ∨ (e=d+2 ∧ p.kind d=false ∧ p.kind (d+1)=true)) := by
  obtain ⟨_,_,_,r,l,_,_⟩ := x
  obtain ⟨_,_,_,w,h,_,_⟩ := y
  exact l.launch_gap r h w lt

theorem Terminal.ordered (x : Terminal p d m t) (y : Terminal p e n v)
    (a : Reads p u) (s : Survives u) (hu : u%18=9) (lt : d<e) : t<v := by
  have b : 13≤nextU u := by rw [nextU,if_pos (by omega)];omega
  exact lt_of_not_ge (fun le => (x.upper a s hu).not_gt
    (p.past_cutoff b (x.spacing y lt).1 (y.cross a s hu) le))


private theorem lower11 (hu : u%18=9) (m : ℕ) :
    11*(m*nextU u) ≤ 12*(m*(nextU u-1)) := by
  have hi : 13≤nextU u := by rw [nextU,if_pos (by omega)];omega
  rw [Nat.mul_left_comm 11,Nat.mul_left_comm 12]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem quietB (l : Link p q d m c)
    (a : Reads p u) (s : Survives u) (hu : u%18=9)
    (j : ℕ) (hi : 12*(m*(nextU u-1)) < cost p (d+j))
    (e : p.kind (d+j)=false)
    (quiet : Tiny (q.node j) (q.node (j+1)) (q.kind j)) :
    19*(m*nextU u) < cost p (d+j) := by
  let x := nextU^[d+j+1] u
  let Q := (q.node j).scale
  have qp : 0<Q := by have := (q.good j).2.1;unfold Q;omega
  have lohi := a.bounds s (by omega) (d+j)
  dsimp only at lohi
  rw [l.scale j,Nat.mul_comm m,Nat.mul_assoc Q,Nat.mul_assoc Q] at lohi
  change Q*(m*(nextU u-1)) ≤ cost p (d+j)*(x-1) ∧ cost p (d+j)*x ≤ Q*(m*nextU u) at lohi
  have b := lower11 hu m
  have fit : m*nextU u < cost p (d+j) := by omega
  have small : x<Q := by
    have g := lohi.2.trans_lt (Nat.mul_lt_mul_of_pos_left fit qp)
    rw [Nat.mul_comm Q] at g
    exact Nat.lt_of_mul_lt_mul_left g
  have base : x=(q.node j).base := by
    let r := rest p (u/18) (d+j)
    have eq : x=(q.node j).base+Q*(c j+m*r) := by
      unfold x
      rw [p.rest_eq hu s a,val,l.scale j,l.base j]
      unfold r Q
      ring
    have z : c j+m*r=0 := by
      by_contra! bad
      have := Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero bad)
      omega
    rw [eq,z,mul_zero,add_zero]
  have v : val (q.node j) 0=x := by rw [val,mul_zero,add_zero,base]
  have ok : Allowed (val (q.node j) 0) := v.symm ▸ (show Allowed x from s _)
  have o : q.kind j=decide (val (q.node j) 0%2=1) := by
    rw [v,←l.follows]
    exact a _
  have z := (q.move j).low_digit (q.good j) ok o
  rw [Nat.zero_mod] at z
  have f := q.move j
  have w : 21*x < Q := by
    rw [←z,←l.follows,e] at f
    rw [←l.follows,e] at quiet
    simp only [Edge,val,Tiny,mul_zero,add_zero,Bool.false_eq_true,if_false] at f quiet
    unfold Q
    omega
  have h : 19*(m*nextU u) ≤ 21*(m*(nextU u-1)) := by
    have : 13≤nextU u := by rw [nextU,if_pos (by omega)];omega
    rw [Nat.mul_left_comm 19,Nat.mul_left_comm 21]
    exact Nat.mul_le_mul_left _ (by omega)
  have t := Nat.mul_lt_mul_of_pos_left (show 21*(x-1)<Q by omega) (p.cost_pos (d+j))
  have r := Nat.mul_le_mul_left 21 lohi.1
  rw [Nat.mul_left_comm 21 Q,Nat.mul_left_comm 21 (cost p _)] at r
  rw [Nat.mul_comm (cost p _) Q] at t
  exact h.trans_lt (Nat.lt_of_mul_lt_mul_left (r.trans_lt t))

theorem Terminal.after_B (x : Terminal p d m t)
    (a : Reads p u) (s : Survives u) (hu : u%18=9)
    (e : p.kind (t+1)=false) :
    19*(m*nextU u) < cost p (t+1) := by
  have b := x.cross a s hu
  obtain ⟨q,c,j,_,l,rfl,g⟩ := x
  exact quietB l a s hu (j+1) b e (g.2 _ (by omega))

/-- A fourfold increase in launch rank would outpace the intervening
    powers of two. The bound applies to any four launches in order. -/
theorem Terminal.four {d₃ m₃ t₂ t₃ : ℕ}
    (x : Terminal p d m t) (y : Terminal p e n v)
    (z : Terminal p g k t₂) (r : Terminal p d₃ m₃ t₃)
    (a : Reads p u) (s : Survives u) (hu : u%18=9)
    (de : d<e) (eg : e<g) (gd : g<d₃) : t+4 ≤ t₃ := by
  by_contra! bad
  have g₁ := Nat.mul_le_mul_right (nextU u) (x.spacing y de).1
  have g₂ := Nat.mul_le_mul_right (nextU u) (y.spacing z eg).1
  have g₃ := Nat.mul_le_mul_right (nextU u) (z.spacing r gd).1
  rw [Nat.mul_assoc] at g₁ g₂ g₃
  have h := x.upper a s hu
  have b := (lower11 hu m₃).trans_lt (r.cross a s hu)
  have j := p.cost_mono (show t₃+1 ≤ t+1+1+1+1 by omega)
  have := p.cost_step t
  have := p.cost_step (t+1)
  have := p.cost_step (t+1+1)
  have := p.cost_step (t+1+1+1)
  omega


private theorem cost_A {i : ℕ} (a : p.kind i=true) :
    cost p (i+1)=2*cost p i := by
  unfold cost
  rw [blockWidth,zero_add,a,←Nat.mul_assoc 27]
  exact Nat.mul_comm _ 2

/-- Three adjacent terminal dates require shortest possible BA gaps
    between the launches and the four physical rows BBBA. -/
theorem Terminal.triple (x : Terminal p d m t)
    (y : Terminal p e n (t+1)) (z : Terminal p g k (t+1+1))
    (a : Reads p u) (s : Survives u) (hu : u%18=9) (de : d<e) (eg : e<g) :
    (e=d+2 ∧ p.kind d=false ∧ p.kind (d+1)=true) ∧
    (g=e+2 ∧ p.kind e=false ∧ p.kind (e+1)=true) ∧
    p.kind t=false ∧ p.kind (t+1)=false ∧ p.kind (t+1+1)=false ∧
    p.kind (t+1+1+1)=true := by
  have g₁ := Nat.mul_le_mul_right (nextU u) (x.spacing y de).1
  have g₂ := Nat.mul_le_mul_right (nextU u) (y.spacing z eg).1
  rw [Nat.mul_assoc] at g₁ g₂
  have h := x.upper a s hu
  have b := (lower11 hu k).trans_lt (z.cross a s hu)
  have := p.cost_step t
  have := p.cost_step (t+1)
  have := p.cost_step (t+1+1)
  refine ⟨(x.spacing y de).2.resolve_left ?_,(y.spacing z eg).2.resolve_left ?_,
    ?_,?_,?_,?_⟩
  · intro h
    have f := Nat.mul_le_mul_right (nextU u) h
    rw [Nat.mul_assoc] at f
    omega
  · intro h
    have f := Nat.mul_le_mul_right (nextU u) h
    rw [Nat.mul_assoc] at f
    omega
  · cases v : p.kind t with
    | false => rfl
    | true => have := cost_A v; omega
  · cases v : p.kind (t+1) with
    | false => rfl
    | true => have := cost_A v; omega
  · cases v : p.kind (t+1+1) with
    | false => rfl
    | true => have := cost_A v; omega
  · cases v : p.kind (t+1+1+1) with
    | true => rfl
    | false => have := z.after_B a s hu v; omega

/-- A second launch forbids any earlier reading from jumping again at
    or after the later crossing. -/
theorem Link.quiet_after_crossing (l : Link p q d m c) (r : Restart p q d)
    (y : Link p z e n h) (w : Restart p z e)
    (a : Reads p u) (s : Survives u) (hu : u%18=9) (lt : d<e)
    (v j : ℕ) (cross : 12*(n*(nextU u-1)) < cost p (v+1))
    (le : v≤d+j) : Tiny (q.node j) (q.node (j+1)) (q.kind j) := by
  have hi : 13≤nextU u := by rw [nextU,if_pos (by omega)];omega
  have b := p.past_cutoff hi (l.launch_gap r y w lt).1 cross le
  exact (l.test a s hu j (by omega)).2 b

end Collatz.RestartStudy
