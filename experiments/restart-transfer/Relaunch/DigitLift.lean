import Relaunch.Basic

/-! Binary lifts for the surviving class 9 mod 18.
    A node represents every coordinate base + scale * t, t a natural. -/
namespace Collatz.RestartStudy

structure Node where
  base : ℕ
  scale : ℕ

def root : Node := ⟨13,27⟩

def Good (x : Node) : Prop :=
  2 ≤ x.base ∧ x.base < x.scale ∧ x.scale % 2=1

def val (x : Node) (k : ℕ) : ℕ := x.base + x.scale*k

def width (a : Bool) : ℕ := if a then 2 else 8

def Edge (x y : Node) (a : Bool) (d : ℕ) : Prop :=
  d < width a ∧
  if a then y.scale=3*x.scale ∧ 2*y.base+1=3*val x d
  else y.scale=9*x.scale ∧ 8*y.base=9*val x d

theorem root_good : Good root := by unfold Good root;decide

theorem Edge.good {x y : Node} {a : Bool} {d : ℕ} (e : Edge x y a d)
    (g : Good x) : Good y := by
  unfold Good at *
  unfold Edge width val at e
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true] at e
  · have := Nat.mul_le_mul_left x.scale (show d≤7 by omega)
    omega
  · have := Nat.mul_le_mul_left x.scale (show d≤1 by omega)
    omega

theorem Edge.step {x y : Node} {a : Bool} {d : ℕ} (e : Edge x y a d) (k : ℕ) :
    Allowed (val x (d+width a*k)) ∧ nextU (val x (d+width a*k)) = val y k := by
  unfold Edge val width at e
  unfold Allowed nextU val width
  rw [Nat.mul_add]
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true] at *
  · rw [e.2.1, Nat.mul_left_comm x.scale 8, Nat.mul_assoc 9]
    split <;> omega
  · rw [e.2.1, Nat.mul_left_comm x.scale 2, Nat.mul_assoc 3 x.scale]
    split <;> omega

theorem Edge.spike {x y : Node} {a : Bool} {d : ℕ} (e : Edge x y a d)
    (g : Good x) (p : 0<d) : y.scale < 8*y.base := by
  have := Nat.le_mul_of_pos_right x.scale p
  unfold Good at g
  unfold Edge val width at e
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true] at e <;> omega

theorem Edge.shrink {x y : Node} {a : Bool} (e : Edge x y a 0) :
    2*y.base*x.scale ≤ x.base*y.scale := by
  unfold Edge val at e
  simp only [Nat.mul_zero,Nat.add_zero] at e
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true] at e
  · rw [e.2.1,Nat.mul_left_comm x.base 9,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right x.scale (by omega)
  · rw [e.2.1,Nat.mul_left_comm x.base 3,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right x.scale (by omega)

structure Path where
  node : ℕ → Node
  kind : ℕ → Bool
  digit : ℕ → ℕ
  start : node 0=root
  move : ∀ j, Edge (node j) (node (j+1)) (kind j) (digit j)

theorem Path.good (p : Path) (j : ℕ) : Good (p.node j) := by
  induction j with
  | zero => rw [p.start]; exact root_good
  | succ j ih => exact (p.move j).good ih

theorem Path.prefix (p : Path) (j k : ℕ) :
    ∃ u : ℕ, u%18=9 ∧ nextU^[j+1] u=val (p.node j) k ∧
      ∀ i, i≤j → Allowed (nextU^[i] u) := by
  induction j generalizing k with
  | zero =>
    refine ⟨9+18*k,by omega,?_,?_⟩
    · rw [p.start,Function.iterate_one]
      unfold nextU val root
      simp only
      split <;> omega
    · intro i hi
      rw [show i=0 by omega,Function.iterate_zero_apply]
      exact Or.inl (by omega)
  | succ j ih =>
    obtain ⟨u,h,t,f⟩ := ih (p.digit j+width (p.kind j)*k)
    have g := (p.move j).step k
    refine ⟨u,h,?_,?_⟩
    · rw [Function.iterate_succ_apply',t,g.2]
    · intro i hi
      rcases (show i≤j ∨ i=j+1 by omega) with l|l
      · exact f i l
      · rw [l,t]
        exact g.1

def Settled (p : Path) : Prop := ∃ N : ℕ, ∀ j ≥ N, p.digit j=0

def Small (p : Path) : Prop :=
  ∃ N : ℕ, ∀ j ≥ N, 8*(p.node j).base ≤ (p.node j).scale

theorem Path.small_settled (p : Path) (s : Small p) : Settled p := by
  obtain ⟨N,t⟩ := s
  refine ⟨N,fun j hj => ?_⟩
  by_contra! bad
  have := (p.move j).spike (p.good j) (by omega)
  have := t (j+1) (by omega)
  omega

theorem Path.decay (p : Path) (s : Settled p) (M : ℕ) :
    ∃ N : ℕ, ∀ j ≥ N, M*(p.node j).base < (p.node j).scale := by
  obtain ⟨B,h⟩ := s
  have rate (n : ℕ) : 2^n*(p.node (B+n)).base < (p.node (B+n)).scale := by
    induction n with
    | zero =>
      simp
      exact (p.good B).2.1
    | succ n ih =>
      have e := p.move (B+n)
      rw [h _ (by omega)] at e
      have a := (p.good (B+n)).2.1
      have c := (p.good (B+n+1)).2.1
      have t := Nat.mul_le_mul_left (2^n) e.shrink
      rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_succ,←Nat.mul_assoc] at t
      rw [←Nat.add_assoc]
      exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt t
        (by rw [Nat.mul_comm (p.node (B+n+1)).scale]
            exact Nat.mul_lt_mul_of_pos_right ih (by omega)))
  refine ⟨B+M,fun j hj => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, j=B+n := ⟨j-B,by omega⟩
  have hi := Nat.lt_two_pow_self (n:=n)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show M≤2^n by omega)) (rate n)

theorem Path.survivor (p : Path) (s : Settled p) :
    ∃ u : ℕ, u%18=9 ∧ Survives u := by
  obtain ⟨N,g⟩ := s
  obtain ⟨u,e,t,f⟩ := p.prefix N 0
  have tail (n : ℕ) : nextU^[N+n+1] u=val (p.node (N+n)) 0 ∧
      Allowed (nextU^[N+n+1] u) := by
    have h (j : ℕ) : nextU^[N+j+1] u=val (p.node (N+j)) 0 := by
      induction j with
      | zero => exact t
      | succ j ih =>
        have a := (p.move (N+j)).step 0
        simp only [g _ (show N≤N+j by omega),Nat.mul_zero,Nat.add_zero] at a
        rw [←Nat.add_assoc,Function.iterate_succ_apply',ih,a.2]
    have a := (p.move (N+n)).step 0
    simp only [g _ (show N≤N+n by omega),Nat.mul_zero,Nat.add_zero] at a
    exact ⟨h n,by rw [h];exact a.1⟩
  refine ⟨u,e,fun i => ?_⟩
  rcases le_or_gt i N with lt|gt
  · exact f i lt
  · rw [show i=N+(i-N-1)+1 by omega]
    exact (tail _).2

def choose (x : Node) (a : Bool) (d : ℕ) : Node :=
  ⟨nextU (val x d), if a then 3*x.scale else 9*x.scale⟩

private theorem lift {x : Node} {k : ℕ} {a : Bool}
    (s : Allowed (val x k)) (kind : a = decide (val x k%2=1)) :
    Edge x (choose x a (k%width a)) a (k%width a) ∧
    nextU (val x k) = val (choose x a (k%width a)) (k/width a) := by
  have decomp : val x k = val x (k%width a) + width a*(x.scale*(k/width a)) := by
    unfold val
    rw [Nat.add_assoc,Nat.mul_left_comm (width a),←Nat.mul_add,Nat.mod_add_div]
  have e : Edge x (choose x a (k%width a)) a (k%width a) := by
    refine ⟨Nat.mod_lt _ (by cases a <;> decide),?_⟩
    unfold choose
    unfold Allowed at s
    cases a <;> simp [width,nextU] at s decomp kind ⊢ <;> split <;> omega
  refine ⟨e,?_⟩
  have h := (e.step (k/width a)).2
  rwa [Nat.mod_add_div] at h

theorem settled_of_survivor {u : ℕ} (hu : u%18=9) (s : Survives u) :
    ∃ p : Path, Settled p := by
  let rem : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (u/18)
    (fun j k => k / width (decide (nextU^[j+1] u%2=1)))
  let a (j : ℕ) := decide (nextU^[j+1] u%2=1)
  let d (j : ℕ) := rem j % width (a j)
  let x : ℕ → Node := Nat.rec (motive:=fun _ => Node) root
    (fun j z => choose z (a j) (d j))
  have val_eq (j : ℕ) : nextU^[j+1] u=val (x j) (rem j) := by
    induction j with
    | zero =>
      change nextU u=val root (u/18)
      unfold nextU val root
      simp only
      split <;> omega
    | succ j ih =>
      have al := s (j+1)
      rw [ih] at al
      rw [Function.iterate_succ_apply',ih]
      exact (lift (a:=a j) al (by unfold a;rw [ih])).2
  have moves (j : ℕ) : Edge (x j) (x (j+1)) (a j) (d j) := by
    have al := s (j+1)
    rw [val_eq] at al
    exact (lift (a:=a j) al (by unfold a;rw [val_eq])).1
  have small (j : ℕ) : rem j ≤ u/18-j := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change rem j / width (a j) ≤ _
      cases a j <;> simp only [width,Bool.false_eq_true,if_true,if_false] <;> omega
  refine ⟨⟨x,a,d,rfl,moves⟩,u/18,fun j hj => ?_⟩
  change rem j % width (a j)=0
  have := small j
  rw [show rem j=0 by omega,Nat.zero_mod]

theorem Path.scale (p : Path) (j : ℕ) :
    j+27 ≤ (p.node j).scale ∧ Nat.Coprime 7 (p.node j).scale := by
  induction j with
  | zero => rw [p.start];decide
  | succ j ih =>
    have t := p.move j
    unfold Edge at t
    split at t
    · rw [t.2.1]
      exact ⟨by omega,(show Nat.Coprime 7 3 by decide).mul_right ih.2⟩
    · rw [t.2.1]
      exact ⟨by omega,(show Nat.Coprime 7 9 by decide).mul_right ih.2⟩

private def deviation (x : Node) (d : ℕ) :=
  (7*x.base-d*x.scale)+(d*x.scale-7*x.base)

private theorem deviation_step {x y : Node} {d : ℕ} (e : Edge x y false d) :
    8*deviation y d=9*deviation x d := by
  simp only [Edge,val,Bool.false_eq_true,if_false] at e
  unfold deviation
  rw [e.2.1,Nat.mul_left_comm d 9,Nat.mul_comm d x.scale]
  omega

theorem Path.no_constant_even (p : Path) (N d : ℕ) :
    ¬ ∀ j ≥ N, Edge (p.node j) (p.node (j+1)) false d := by
  intro t
  let z := deviation (p.node N) d
  have climb (n : ℕ) : 8^n*deviation (p.node (N+n)) d=9^n*z := by
    induction n with
    | zero => simp [z]
    | succ n ih =>
      have e := deviation_step (t (N+n) (by omega))
      rw [←Nat.add_assoc,pow_succ 8,Nat.mul_assoc,e,Nat.mul_left_comm,ih,
        pow_succ' 9,Nat.mul_assoc]
  have dv : 8^z ∣ z :=
    ((show Nat.Coprime 8 9 by decide).pow z z).dvd_of_dvd_mul_left ⟨_,(climb z).symm⟩
  have zero : z=0 := by
    by_contra! bad
    have l := Nat.le_of_dvd (show 0<z by omega) dv
    exact (Nat.lt_two_pow_self (n:=z)).not_ge
      ((Nat.pow_le_pow_left (by decide : 2≤8) z).trans l)
  unfold z deviation at zero
  have same : d*(p.node N).scale = 7*(p.node N).base := by omega
  have dv7 := (p.scale N).2.dvd_of_dvd_mul_right (show 7 ∣ d*(p.node N).scale from ⟨_,same⟩)
  have g := p.good N
  unfold Good at g
  have l : d<7 := Nat.lt_of_mul_lt_mul_right
    (show d*(p.node N).scale < 7*(p.node N).scale by rw [same];omega)
  rw [show d=0 by omega,Nat.zero_mul] at same
  omega

/-- Equivalent to |y.base/y.scale − x.base/x.scale| < 1/24 on an edge.
    The denominators are related by the factor f. -/
def Tiny (x y : Node) (a : Bool) :=
  let f := if a then 3 else 9
  24*(f*x.base) < 24*y.base+y.scale ∧ 24*y.base < 24*(f*x.base)+y.scale

def center (a : Bool) (d : ℕ) := if a then 7*d else d

def CloseTo (x : Node) (c m : ℕ) : Prop :=
  21*x.base < 3*(c*x.scale)+m*x.scale ∧ 3*(c*x.scale) < 21*x.base+m*x.scale

private theorem tiny_center {x y : Node} {a : Bool} {d : ℕ}
    (e : Edge x y a d) (t : Tiny x y a) (l : 81 ≤ x.scale) :
    CloseTo x (center a d) 2 ∧ CloseTo y (center a d) 1 := by
  unfold Edge val width at e
  unfold Tiny at t
  cases a with
  | true =>
    simp only [if_true] at e t
    simp only [CloseTo,center,if_true,e.2.1]
    rcases (show d=0 ∨ d=1 by omega) with u|u <;>
      rw [u] at e ⊢ <;> simp only [Nat.mul_zero,Nat.zero_mul,Nat.mul_one] at e ⊢ <;> omega
  | false =>
    simp only [Bool.false_eq_true,if_false] at e t
    simp only [CloseTo,center,Bool.false_eq_true,if_false,e.2.1]
    rw [Nat.mul_left_comm d 9,Nat.mul_comm d x.scale]
    omega

private theorem same_center {x : Node} {c e : ℕ}
    (h : CloseTo x c 1) (k : CloseTo x e 2) : c=e := by
  unfold CloseTo at h k
  rcases lt_trichotomy c e with lt|eq|gt
  · have t := Nat.mul_le_mul_right x.scale (show c+1≤e by omega)
    rw [Nat.succ_mul] at t
    omega
  · exact eq
  · have t := Nat.mul_le_mul_right x.scale (show e+1≤c by omega)
    rw [Nat.succ_mul] at t
    omega

def Quiet (p : Path) : Prop :=
  ∃ N : ℕ, ∀ j ≥ N, Tiny (p.node j) (p.node (j+1)) (p.kind j)

def Maximal (p : Path) : Prop :=
  ∃ N : ℕ, ∀ j ≥ N, p.digit j+1=width (p.kind j)

theorem Path.quiet_dichotomy (p : Path) (q : Quiet p) : Settled p ∨ Maximal p := by
  obtain ⟨N,t⟩ := q
  let B := N+81
  let c (j : ℕ) := center (p.kind j) (p.digit j)
  have close (j : ℕ) (l : B≤j) :
      CloseTo (p.node j) (c j) 2 ∧ CloseTo (p.node (j+1)) (c j) 1 :=
    tiny_center (p.move j) (t j (by unfold B at l; omega))
      (by have := (p.scale j).1;unfold B at l;omega)
  have constant (j : ℕ) (l : B≤j) : c j = c B := by
    induction j, l using Nat.le_induction with
    | base => rfl
    | succ j h ih => exact (same_center (close j h).2 (close (j+1) (by omega)).1).symm.trans ih
  have ends : c B=0 ∨ c B=7 := by
    by_contra! bad
    apply p.no_constant_even B (c B)
    intro j l
    have e := p.move j
    have r := constant j l
    change center (p.kind j) (p.digit j) = _ at r
    cases a : p.kind j with
    | false =>
      rw [a] at e r
      change p.digit j=c B at r
      rwa [r] at e
    | true =>
      rw [a] at e r
      have d : p.digit j < 2 := e.1
      change 7*p.digit j = c B at r
      omega
  rcases ends with h|h
  · left
    refine ⟨B, fun j l => ?_⟩
    have e := (constant j l).trans h
    change center (p.kind j) (p.digit j)=0 at e
    unfold center at e
    split at e <;> omega
  · right
    refine ⟨B, fun j l => ?_⟩
    have e := (constant j l).trans h
    change center (p.kind j) (p.digit j)=7 at e
    unfold center at e
    unfold width
    cases z : p.kind j <;> rw [z] at e <;> simp only [Bool.false_eq_true,if_false,if_true] at e ⊢ <;> omega

theorem Path.quiet (p : Path) (s : Settled p) : Quiet p := by
  obtain ⟨N,t⟩ := p.decay s 24
  refine ⟨N,fun j l => ?_⟩
  have a := t j l
  have b := t (j+1) (by omega)
  have e := p.move j
  unfold Edge at e
  unfold Tiny
  split at e
  · rw [if_pos (by assumption)]
    omega
  · rw [if_neg (by assumption)]
    omega

theorem jump_iff :
    (∃ u : ℕ, u%18=9 ∧ Survives u) ↔ ∃ p : Path, Quiet p ∧ ¬Maximal p := by
  constructor
  · rintro ⟨u,h,s⟩
    obtain ⟨p,z⟩ := settled_of_survivor h s
    refine ⟨p,p.quiet z,?_⟩
    rintro ⟨N,r⟩
    obtain ⟨M,t⟩ := z
    have a := r (N+M) (by omega)
    rw [t _ (by omega)] at a
    unfold width at a
    split at a <;> omega
  · rintro ⟨p,q,m⟩
    exact p.survivor ((p.quiet_dichotomy q).resolve_right m)

theorem small_iff :
    (∃ u : ℕ, u%18=9 ∧ Survives u) ↔ ∃ p : Path, Small p := by
  constructor
  · rintro ⟨u,h,s⟩
    obtain ⟨p,z⟩ := settled_of_survivor h s
    obtain ⟨N,g⟩ := p.decay z 8
    exact ⟨p,N,fun j l => (g j l).le⟩
  · rintro ⟨p,q⟩
    exact p.survivor (p.small_settled q)

end Collatz.RestartStudy
