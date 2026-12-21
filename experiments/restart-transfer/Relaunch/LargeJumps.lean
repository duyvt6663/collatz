import Relaunch.DigitLift

/-! A stronger local jump dichotomy. Small jumps allow two additional
    alternating patterns, ruled out by a separate integer obstruction. -/
namespace Collatz.RestartStudy

/-- The jump size on an edge is strictly below 7/100. -/
def Gentle (x y : Node) (a : Bool) :=
  let f := if a then 3 else 9
  100*(f*x.base) < 100*y.base+7*y.scale ∧
  100*y.base < 100*(f*x.base)+7*y.scale

/-- Distance from 7r to an integral center, measured in thousandths. -/
def Zone (x : Node) (c m : ℕ) : Prop :=
  7000*x.base < 1000*(c*x.scale)+m*x.scale ∧
  1000*(c*x.scale) < 7000*x.base+m*x.scale

theorem Edge.zones {x y : Node} {a : Bool} {d : ℕ}
    (e : Edge x y a d) (t : Gentle x y a) (l : 270≤x.scale) :
    Zone x (center a d) (if a then 990 else 560) ∧
    Zone y (center a d) (if a then 500 else 70) := by
  unfold Edge val width at e
  unfold Gentle at t
  cases a with
  | true =>
    simp only [if_true] at e t
    simp only [Zone,center,if_true,e.2.1]
    rcases (show d=0 ∨ d=1 by omega) with u|u <;>
      rw [u] at e ⊢ <;> simp only [Nat.mul_zero,Nat.zero_mul,Nat.mul_one] at e ⊢ <;> omega
  | false =>
    simp only [Bool.false_eq_true,if_false] at e t
    simp only [Zone,center,Bool.false_eq_true,if_false,e.2.1]
    rw [Nat.mul_left_comm d 9,Nat.mul_comm d x.scale]
    omega

private theorem one_side {x : Node} {u v c d t : ℕ}
    (a : Zone x c u) (b : Zone x d v) (h : u+v≤1000*(t+1)) : c≤d+t := by
  unfold Zone at a b
  by_contra! bad
  have p := Nat.mul_le_mul_right x.scale (show d+t+1≤c by omega)
  have q := Nat.mul_le_mul_right x.scale h
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at p
  rw [Nat.add_mul,Nat.mul_assoc 1000,Nat.add_mul t,Nat.one_mul] at q
  omega

private theorem center_equal {x : Node} {u v c d : ℕ}
    (a : Zone x c u) (b : Zone x d v) (h : u+v≤1000) : c=d := by
  have := one_side (t:=0) a b (by omega)
  have := one_side (t:=0) b a (by omega)
  omega

/-- Neighboring distinct centers are forced into an alternating pair. -/
theorem Edge.pair_rule {x y z : Node} {a b : Bool} {d f : ℕ}
    (e : Edge x y a d) (h : Edge y z b f) (t : Gentle x y a) (u : Gentle y z b)
    (l : 270≤x.scale) (m : 270≤y.scale) (ne : center a d ≠ center b f) :
    (a=true ∧ b=false ∧ ((d=0 ∧ f=1) ∨ (d=1 ∧ f=6))) ∨
    (a=false ∧ b=true ∧ ((d=1 ∧ f=0) ∨ (d=6 ∧ f=1))) := by
  have r := (e.zones t l).2
  have s := (h.zones u m).1
  have dd := e.1
  have ff := h.1
  cases a <;> cases b <;>
    simp only [if_true,if_false,Bool.false_eq_true,width,center,
      true_and,false_and,false_or,or_false] at r s dd ff ne ⊢
  · exact (ne (center_equal r s (by decide))).elim
  all_goals
    have := one_side (t:=1) r s (by decide)
    have := one_side (t:=1) s r (by decide)
    omega

private theorem closer_odd {x y : Node} {d : ℕ}
    (e : Edge x y true d) (z : Zone x (center true d) 500)
    (l : 270≤x.scale) : Zone y (center true d) 260 := by
  simp only [Edge,width,if_true,val] at e
  simp only [Zone,center,if_true,e.2.1] at z ⊢
  rcases (show d=0 ∨ d=1 by omega) with u|u <;>
    rw [u] at e z ⊢ <;> simp only [Nat.mul_zero,Nat.zero_mul,Nat.mul_one] at e z ⊢ <;> omega

private theorem closer_even {x y : Node} {d : ℕ}
    (e : Edge x y false d) (z : Zone x (center false d) 70) :
    Zone y (center false d) 9 := by
  simp only [Edge,val,Bool.false_eq_true,if_false] at e
  simp only [Zone,center,Bool.false_eq_true,if_false,e.2.1] at z ⊢
  rw [Nat.mul_comm d x.scale] at z
  rw [Nat.mul_left_comm d 9,Nat.mul_comm d x.scale]
  omega

/-- Three gentle edges have a deterministic rule for the next center
    once two equal centers have appeared. -/
theorem Edge.triple_rule {x y z w : Node} {a b c : Bool} {d f g : ℕ}
    (e : Edge x y a d) (h : Edge y z b f) (k : Edge z w c g)
    (t : Gentle x y a) (u : Gentle y z b) (v : Gentle z w c)
    (l : 270≤x.scale) (m : 270≤y.scale) (n : 270≤z.scale)
    (eq : center a d = center b f) : center b f = center c g := by
  by_contra ne
  have r := (e.zones t l).2
  rw [eq] at r
  have s := (k.zones v n).1
  rcases h.pair_rule k u v m n ne with ⟨rfl,rfl,_⟩|⟨rfl,rfl,df⟩
  · have r' : Zone y (center true f) 500 := by
      cases a
      · change Zone y _ 70 at r
        unfold Zone at r ⊢
        omega
      · exact r
    exact ne (center_equal (closer_odd h r' m) s (by decide))
  · have aa : a=false := by
      by_contra! bad
      rw [show a=true by cases a <;> simp_all] at eq
      change 7*d=f at eq
      omega
    rw [aa] at r
    exact ne (center_equal (closer_even h r) s (by decide))

/-- Arithmetic obstruction for the two alternating tails. -/
def offset (x : Node) (c : ℕ) : ℕ :=
  (165*x.base-(c*x.scale+135))+(c*x.scale+135-165*x.base)

theorem alternating_step {x y z : Node} {d f : ℕ}
    (e : Edge x y true d) (h : Edge y z false f)
    (a : (d=0 ∧ f=1) ∨ (d=1 ∧ f=6)) :
    16*offset z (22+121*d)=27*offset x (22+121*d) := by
  simp only [Edge,val,Bool.false_eq_true,if_false,if_true] at e h
  unfold offset
  rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [Nat.mul_zero,Nat.mul_one, Nat.add_zero] at e h ⊢ <;> omega

theorem offset_pos (x : Node) (d : ℕ) : 0<offset x (22+121*d) := by
  unfold offset
  rw [Nat.add_mul 22,Nat.mul_assoc 121]
  omega

theorem Path.no_alternating (p : Path) (N d f : ℕ)
    (a : (d=0 ∧ f=1) ∨ (d=1 ∧ f=6)) :
    ¬∀ i, Edge (p.node (N+2*i)) (p.node (N+2*i+1)) true d ∧
         Edge (p.node (N+2*i+1)) (p.node (N+2*i+2)) false f := by
  intro q
  let z := offset (p.node N) (22+121*d)
  have climb (i : ℕ) :
      16^i*offset (p.node (N+2*i)) (22+121*d)=27^i*z := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have e := alternating_step (q i).1 (q i).2 a
      rw [show N+2*(i+1)=N+2*i+2 by omega,pow_succ 16,Nat.mul_assoc,e,
        Nat.mul_left_comm,ih,pow_succ' 27,Nat.mul_assoc]
  have dv : 16^z∣z :=
    ((show Nat.Coprime 16 27 by decide).pow z z).dvd_of_dvd_mul_left ⟨_,(climb z).symm⟩
  exact (Nat.lt_two_pow_self (n:=z)).not_ge
    ((Nat.pow_le_pow_left (by decide : 2≤16) z).trans (Nat.le_of_dvd (offset_pos _ d) dv))

def GentleTail (p : Path) :=
  ∃ N, ∀ j≥N, Gentle (p.node j) (p.node (j+1)) (p.kind j)

theorem Path.gentle_dichotomy (p : Path) (q : GentleTail p) : Settled p ∨ Maximal p := by
  obtain ⟨N,t⟩ := q
  let B := N+270
  let c (j : ℕ) := center (p.kind j) (p.digit j)
  have g (j : ℕ) (l : B≤j) : Gentle (p.node j) (p.node (j+1)) (p.kind j) :=
    t _ (by unfold B at l;omega)
  have w (j : ℕ) (l : B≤j) : 270≤(p.node j).scale :=
    by have := (p.scale j).1;unfold B at l;omega
  by_cases hit : ∃ j≥B, c j=c (j+1)
  · obtain ⟨k,L,h⟩ := hit
    have stay (j : ℕ) (l : k≤j) : c j=c k ∧ c j=c (j+1) := by
      induction j, l using Nat.le_induction with
      | base => exact ⟨rfl,h⟩
      | succ j a ih =>
        refine ⟨ih.2.symm.trans ih.1,?_⟩
        exact (p.move j).triple_rule (p.move (j+1)) (p.move (j+2)) (g _ (by omega))
          (g _ (by omega)) (g _ (by omega)) (w _ (by omega)) (w _ (by omega))
          (w _ (by omega)) ih.2
    have ends : c k=0 ∨ c k=7 := by
      by_contra! bad
      apply p.no_constant_even k (c k)
      intro j l
      have e := p.move j
      have r := (stay j l).1
      change center (p.kind j) (p.digit j) = _ at r
      cases a : p.kind j with
      | false =>
        rw [a] at e r
        change p.digit j=c k at r
        rwa [r] at e
      | true =>
        rw [a] at e r
        have d : p.digit j < 2 := e.1
        change 7*p.digit j = c k at r
        omega
    rcases ends with h|h
    · left
      refine ⟨k, fun j l => ?_⟩
      have e := (stay j l).1.trans h
      change center (p.kind j) (p.digit j)=0 at e
      unfold center at e
      split at e <;> omega
    · right
      refine ⟨k, fun j l => ?_⟩
      have e := (stay j l).1.trans h
      change center (p.kind j) (p.digit j)=7 at e
      unfold center at e
      unfold width
      cases z : p.kind j <;> rw [z] at e <;>
        simp only [Bool.false_eq_true,if_false,if_true] at e ⊢ <;> omega
  · push Not at hit
    have sw (j : ℕ) (l : B≤j) := (p.move j).pair_rule (p.move (j+1)) (g _ l)
      (g _ (by omega)) (w _ l) (w _ (by omega)) (hit j l)
    obtain ⟨k,L,k0⟩ : ∃ k≥B, p.kind k=true := by
      rcases sw B le_rfl with h|h
      · exact ⟨B,le_rfl,h.1⟩
      · exact ⟨B+1,by omega,h.2.1⟩
    have kd : (p.digit k=0 ∧ p.digit (k+1)=1) ∨
              (p.digit k=1 ∧ p.digit (k+1)=6) := by
      rcases sw k L with h|h
      · exact h.2.2
      · simp [k0] at h
    have rep (i : ℕ) : p.kind (k+2*i)=true ∧ p.digit (k+2*i)=p.digit k := by
      induction i with
      | zero => simp [k0]
      | succ i ih =>
        rw [show k+2*(i+1)=k+2*i+1+1 by omega]
        rcases sw (k+2*i) (by omega) with h|h
        · rcases sw (k+2*i+1) (by omega) with f|f
          · have := h.2.1; simp [this] at f
          · exact ⟨f.2.1,by have := h.2.2;have := f.2.2;omega⟩
        · simp [ih.1] at h
    exfalso
    apply p.no_alternating k _ _ kd
    intro i
    rcases sw (k+2*i) (by omega) with h|h
    · have e := p.move (k+2*i)
      have f := p.move (k+2*i+1)
      rw [h.1,(rep i).2] at e
      rw [h.2.1,show p.digit (k+2*i+1)=p.digit (k+1) by
        have := h.2.2;have := (rep i).2;omega] at f
      exact ⟨e,f⟩
    · simp [(rep i).1] at h

theorem Path.strong_jumps (p : Path) (m : ¬Maximal p) (s : ¬Settled p) (N : ℕ) :
    ∃ j≥N, ¬Gentle (p.node j) (p.node (j+1)) (p.kind j) := by
  by_contra! bad
  exact s ((p.gentle_dichotomy ⟨N,bad⟩).resolve_right m)

theorem Tiny.gentle {x y : Node} {a : Bool} (t : Tiny x y a) : Gentle x y a := by
  unfold Tiny at t
  unfold Gentle
  cases a <;> simp only [if_true,if_false,Bool.false_eq_true] at t ⊢ <;> omega

theorem strong_jump_iff :
    (∃ u : ℕ, u%18=9 ∧ Survives u) ↔ ∃ p : Path, GentleTail p ∧ ¬Maximal p := by
  constructor
  · intro h
    obtain ⟨p,⟨N,t⟩,m⟩ := jump_iff.mp h
    exact ⟨p,⟨N,fun j l => (t j l).gentle⟩,m⟩
  · rintro ⟨p,q,m⟩
    exact p.survivor ((p.gentle_dichotomy q).resolve_right m)

end Collatz.RestartStudy
