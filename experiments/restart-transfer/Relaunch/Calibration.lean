import Relaunch.Window

/-! Classify a zero-quotient jump using widths, scales and any common later endpoint. -/
namespace Collatz.RestartStudy

def rowCut (a : Bool) : ℕ := if a then 12 else 21

/-- Every base is a possible output with valid recent history. -/
private theorem residues (q : Path) (j : ℕ) :
    (q.node j).scale%27=0 ∧ ((q.node j).scale%24=3 ∨ (q.node j).scale%24=9) ∧ (q.node j).scale%7≠0 ∧
    ((q.node j).base%9=0 ∨ (q.node j).base%9=1 ∨ (q.node j).base%9=4) := by
  induction j with
  | zero => rw [q.start];decide
  | succ j ih =>
    have e := q.move j
    have md : ((q.node j).scale*q.digit j)%3=0 := by
      rw [Nat.mul_mod,show (q.node j).scale%3=0 by omega,zero_mul];rfl
    unfold Edge val at e
    split at e <;> omega

private theorem gapA {Q b : ℕ} (hq : Q%27=0) (par : Q%24=3 ∨ Q%24=9)
    (hb : b%9=0 ∨ b%9=1 ∨ b%9=4) (odd : b%2=1) :
    Q<12*(b-1) ∨ 12*b+4<Q := by
  by_contra! h
  have v : 12*b=Q+3 ∨ 12*b=Q+9 := by omega
  omega

private theorem gapB {Q b : ℕ} (hq : Q%27=0) (par : Q%24=3 ∨ Q%24=9) (sev : Q%7≠0)
    (hb : b%9=0 ∨ b%9=1 ∨ b%9=4) (even : b%8=0) :
    Q<21*(b-1) ∨ 21*b<Q := by
  by_contra! h
  have v : 21*b=Q+15 ∨ 21*b=Q+21 := by omega
  omega

/-- A zero digit leaves a full unit of separation on either side of the row cutoff. -/
theorem Path.zero_cut (q : Path) (j : ℕ) (z : q.digit j=0) :
    (¬Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧
      (q.node j).scale < rowCut (q.kind j)*((q.node j).base-1)) ∨
    (Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧
      rowCut (q.kind j)*(q.node j).base < (q.node j).scale) := by
  have r := residues q j
  have e := q.move j
  rw [z] at e
  have g := (q.good j).1
  rcases r with ⟨hq,par,sev,hb⟩
  cases a : q.kind j <;>
    simp only [Edge,val,Tiny,rowCut,a,mul_zero,add_zero,Bool.false_eq_true,if_false,if_true] at e ⊢
  · have even : (q.node j).base%8=0 := by omega
    have := gapB hq par sev hb even
    omega
  · have odd : (q.node j).base%2=1 := by omega
    have := gapA hq par hb odd
    omega

/-- Any later endpoint, calibrated to time t, is within one unit of the actual state. -/
theorem Reads.calibration {p : Path} {u : ℕ} (a : Reads p u) (s : Survives u)
    (hu : 2≤u) (t N : ℕ) (l : t≤N) :
    let C := cost p t * (p.node N).scale
    let D := cost p N * (p.node t).scale
    C*(nextU^[t+1] u-1) ≤ D*(nextU^[N+1] u-1) ∧
    D*nextU^[N+1] u ≤ C*nextU^[t+1] u := by
  dsimp only
  induction N,l using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ n _ ih =>
    let x := nextU^[n+1] u
    let f := factor (p.kind n)
    let w := width (p.kind n)
    have g : 2≤x := le_trans hu (le_trans (Nat.le_add_right _ _) (s.increase hu (n+1)))
    have v : Allowed x := s _
    have e : p.kind n=decide (x%2=1) := a n
    have step : f*(x-1) ≤ w*(nextU x-1) ∧ w*nextU x ≤ f*x := by
      unfold f w
      unfold Allowed at v
      unfold factor width nextU
      rw [e]
      by_cases o : x%2=1 <;> simp only [o,decide_true,decide_false,if_true,if_false,
        Bool.false_eq_true] <;> omega
    have sc : (p.node (n+1)).scale=f*(p.node n).scale := by
      have ed := p.move n
      unfold Edge at ed
      unfold f factor
      split at ed <;> split <;> first | contradiction | exact ed.2.1
    have cs : cost p (n+1)=w*cost p n := by
      simp only [cost,blockWidth,zero_add,w]
      ring
    rw [sc,cs,Function.iterate_succ_apply' nextU (n+1)]
    let C := cost p t*(p.node n).scale
    let D := cost p n*(p.node t).scale
    rw [Nat.mul_left_comm (cost p t) f, Nat.mul_assoc w, Nat.mul_assoc f, Nat.mul_assoc f,
      Nat.mul_assoc w,Nat.mul_assoc w]
    change f*(C*(nextU^[t+1] u-1)) ≤ w*(D*(nextU x-1)) ∧ w*(D*nextU x) ≤ f*(C*nextU^[t+1] u)
    constructor
    · refine (Nat.mul_le_mul_left f ih.1).trans ?_
      change f*(D*(x-1)) ≤ _
      rw [Nat.mul_left_comm f D,Nat.mul_left_comm w D]
      exact Nat.mul_le_mul_left D step.1
    · refine le_trans ?_ (Nat.mul_le_mul_left f ih.2)
      change _ ≤ f*(D*x)
      rw [Nat.mul_left_comm f D,Nat.mul_left_comm w D]
      exact Nat.mul_le_mul_left D step.2

/-- A fixed integral test for every reading and every aligned date with zero
    quotient, using the same later endpoint N for all such comparisons. -/
theorem Link.calibrated {p q : Path} {d m u : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    (a : Reads p u) (s : Survives u) (hu : u%18=9)
    (j N : ℕ) (l : d+j≤N)
    (fit : nextU^[d+j+1] u < (q.node j).scale) :
    let C := cost p (d+j)*(p.node N).scale
    let U := m*(cost p N*nextU^[N+1] u)
    let V := rowCut (q.kind j)*U
    (¬Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧ C<V) ∨
    (Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧ V<C) := by
  let t := d+j
  let x := nextU^[t+1] u
  let Q := (q.node j).scale
  let C := cost p t*(p.node N).scale
  let U := m*(cost p N*nextU^[N+1] u)
  let r := rowCut (q.kind j)
  have exactBase : x=(q.node j).base := by
    let k := rest p (u/18) t
    have eq : x=(q.node j).base+Q*(c j+m*k) := by
      unfold x t
      rw [p.rest_eq hu s a,val,h.scale j,h.base j]
      unfold k t Q
      ring
    have z : c j+m*k=0 := by
      by_contra! bad
      have := Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero bad)
      change x<Q at fit
      omega
    rw [eq,z,mul_zero,add_zero]
  have base : val (q.node j) 0=x := by rw [val,mul_zero,add_zero,exactBase]
  have v : Allowed (val (q.node j) 0) := base.symm ▸ (show Allowed x from s _)
  have o : q.kind j=decide (val (q.node j) 0%2=1) := by
    rw [base,←h.follows]
    exact a _
  have z := (q.move j).low_digit (q.good j) v o
  rw [Nat.zero_mod] at z
  have ca := a.calibration s (by omega) (d+j) N l
  dsimp only at ca
  rw [h.scale j] at ca
  have lo : C*(x-1) ≤ Q*U := by
    refine ca.1.trans ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_)
    unfold U Q
    exact le_of_eq (by ring)
  have hi : Q*U ≤ C*x := by
    refine le_trans ?_ ca.2
    unfold U Q
    exact le_of_eq (by ring)
  have pos : 0<C := Nat.mul_pos (p.cost_pos t)
    ((p.cost_pos N).trans_le (p.cost_scale N))
  rcases q.zero_cut j z.symm with ⟨hit,b⟩|⟨quiet,b⟩
  · refine Or.inl ⟨hit,?_⟩
    rw [←exactBase] at b
    have f := (Nat.mul_lt_mul_of_pos_left b pos).trans_le (by
      rw [Nat.mul_left_comm C r]
      exact Nat.mul_le_mul_left r lo : C*(r*(x-1)) ≤ r*(Q*U))
    rw [Nat.mul_comm C Q,Nat.mul_left_comm r Q] at f
    exact Nat.lt_of_mul_lt_mul_left f
  · refine Or.inr ⟨quiet,?_⟩
    rw [←exactBase] at b
    have f : Q*(r*U) < Q*C := calc
      _ = r*(Q*U) := by ring
      _ ≤ r*(C*x) := Nat.mul_le_mul_left _ hi
      _ = C*(r*x) := by ring
      _ < C*Q := Nat.mul_lt_mul_of_pos_left b pos
      _ = _ := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_left f

end Collatz.RestartStudy
