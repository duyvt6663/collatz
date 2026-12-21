import Relaunch.Calibration

/-! The endpoint test extends to every reading and age, even with nonzero quotient. -/
namespace Collatz.RestartStudy
open private residues from Relaunch.Calibration

/-- Two obstructions to proximity to the B-row jump boundary. -/
private theorem exclusions (q : Path) (j : ℕ) :
    (21*(q.node j).base+(q.node j).scale)%81≠3 ∧
    ∀ k : ℕ, 21*(q.node j).base ≠ (q.node j).scale*k+21 := by
  induction j with
  | zero =>
    rw [q.start]
    simp only [root]
    constructor
    · decide
    · intro k;omega
  | succ j ih =>
    have e := q.move j
    obtain ⟨hq,_,_,hb⟩ := residues q j
    have md : ((q.node j).scale*q.digit j)%9=0 := by
      rw [Nat.mul_mod,show (q.node j).scale%9=0 by omega,zero_mul];rfl
    unfold Edge val at e
    split at e
    · constructor
      · have v : (q.node (j+1)).base%27 ≠ 4 := by omega
        omega
      · intro k b
        rw [e.2.1,Nat.mul_assoc] at b
        have g : 21*q.digit j ≤ 2*k := by
          by_contra! bad
          have hh := Nat.mul_lt_mul_of_pos_left bad (Nat.zero_lt_of_lt (q.good j).2.1)
          rw [Nat.mul_left_comm,Nat.mul_left_comm (q.node j).scale 21] at hh
          have := (q.good j).1
          omega
        apply ih.2 (2*k-21*q.digit j)
        rw [Nat.mul_sub,Nat.mul_left_comm,Nat.mul_left_comm (q.node j).scale 21]
        have := (q.good j).1
        omega
    · constructor
      · omega
      · intro k b
        rw [e.2.1,Nat.mul_assoc] at b
        have hv : ((q.node j).scale*k)%3=0 := by
          rw [Nat.mul_mod,show (q.node j).scale%3=0 by omega,zero_mul];rfl
        omega

private theorem gapAone {Q y : ℕ} (hq : Q%27=0) (par : Q%24=3 ∨ Q%24=9)
    (hb : y%9=0 ∨ y%9=1 ∨ y%9=4) (odd : (y+Q)%2=1) :
    12*y+Q<12*Q ∧ 12*y+Q+4≤12*Q ∨ 12*Q<12*(y-1)+Q := by
  by_contra! h
  have v : 12*Q=12*y+Q+3 := by omega
  omega

private theorem gapBupper {Q y D : ℕ} (hq : Q%27=0) (par : Q%24=3 ∨ Q%24=9)
    (hb : y%9=0 ∨ y%9=1 ∨ y%9=4) (even : (y+D)%8=0)
    (md : D%27=0) (ex : 21*y≠3*D+Q+21) :
    3*D+Q<21*(y-1) ∨ 21*y<3*D+Q := by
  by_contra! h
  have v : 21*y=3*D+Q+15 ∨ 21*y=3*D+Q+21 := by omega
  omega

private theorem gapBlower {Q y D : ℕ} (hq : Q%27=0) (par : Q%24=3 ∨ Q%24=9)
    (hb : y%9=0 ∨ y%9=1 ∨ y%9=4) (even : (y+D)%8=0)
    (md : D%27=0) (ex : (21*y+Q)%81≠3) :
    21*y+Q<3*D ∨ 3*D<21*(y-1)+Q := by
  by_contra! h
  have v : 21*y+Q=3*D+3 ∨ 21*y+Q=3*D+9 := by omega
  omega

def rowCenter (a : Bool) (Q d : ℕ) := (if a then 12 else 3)*(Q*d)

/-- The jump test has a constant strict answer throughout [base-1,base]. -/
theorem Path.digit_cut (q : Path) (j : ℕ) :
    let Q := (q.node j).scale
    let y := (q.node j).base
    let r := rowCut (q.kind j)
    let M := rowCenter (q.kind j) Q (q.digit j)
    (¬Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧
      (M+Q<r*(y-1) ∨ r*y+Q<M)) ∨
    (Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧
      r*y<M+Q ∧ M<r*(y-1)+Q) := by
  dsimp only
  have e := q.move j
  have g := q.good j
  obtain ⟨hq,par,_,hb⟩ := residues q j
  cases a : q.kind j with
  | false =>
    simp only [Edge,val,Tiny,rowCut,rowCenter,a,Bool.false_eq_true,if_false] at e ⊢
    have even : ((q.node j).base+(q.node j).scale*q.digit j)%8=0 := by omega
    have md : ((q.node j).scale*q.digit j)%27=0 := by
      rw [Nat.mul_mod,hq,zero_mul];rfl
    have ex := (exclusions q j).2 (3*q.digit j+1)
    rw [Nat.mul_add,Nat.mul_left_comm (q.node j).scale 3,Nat.mul_one] at ex
    have := gapBupper hq par hb even md ex
    have := gapBlower hq par hb even md (exclusions q j).1
    omega
  | true =>
    have dd : q.digit j=0 ∨ q.digit j=1 := by
      have h := e.1
      rw [a] at h
      change q.digit j<2 at h
      omega
    rcases dd with z|z
    · have b := q.zero_cut j z
      have := g.1
      simp only [rowCenter,rowCut,a,z,if_true,mul_zero] at b ⊢
      rcases b with ⟨h,b⟩|⟨h,b⟩
      · exact Or.inl ⟨h,Or.inl (by omega)⟩
      · exact Or.inr ⟨h,by omega,by omega⟩
    · simp only [Edge,val,Tiny,rowCut,rowCenter,a,z,if_true,mul_one] at e ⊢
      have odd : ((q.node j).base+(q.node j).scale)%2=1 := by omega
      have := gapAone hq par hb odd
      have := g.2.1
      omega

private theorem remainder_bounds {T U Q k x y : ℕ}
    (tp : 0<T) (g : 2≤y) (b : y<Q) (e : x=y+Q*k)
    (lo : T*(x-1)≤Q*U) (hi : Q*U≤T*x) :
    U/T=k ∧ T*(y-1)≤Q*(U%T) ∧ Q*(U%T)≤T*y := by
  have d : x-1=y-1+Q*k := by omega
  rw [d,Nat.mul_add,Nat.mul_left_comm T Q] at lo
  rw [e,Nat.mul_add,Nat.mul_left_comm T Q] at hi
  have kl : T*k≤U := Nat.le_of_mul_le_mul_left
    (le_trans (Nat.le_add_left _ _) lo) (by omega : 0<Q)
  have kh : U<T*(k+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=Q)
    rw [Nat.mul_add T k,mul_one,Nat.mul_add Q]
    have w := Nat.mul_lt_mul_of_pos_left b tp
    rw [Nat.mul_comm T Q] at w
    omega
  have h : U/T=k := Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
  have eq := Nat.mod_add_div U T
  rw [h] at eq
  rw [←eq,Nat.mul_add Q] at lo hi
  exact ⟨h,by omega,by omega⟩

private theorem normalized {T U Q x r M G : ℕ} (tp : 0<T)
    (sc : T*M=Q*G)
    (lo : T*(x-1)≤Q*U) (hi : Q*U≤T*x) :
    ((M+Q<r*(x-1) ∨ r*x+Q<M) → (G+T<r*U ∨ r*U+T<G)) ∧
    (r*x<M+Q ∧ M<r*(x-1)+Q → r*U<G+T ∧ G<r*U+T) := by
  have xl := Nat.mul_le_mul_left r lo
  have xh := Nat.mul_le_mul_left r hi
  rw [Nat.mul_left_comm r T,Nat.mul_left_comm r Q] at xl xh
  constructor
  · rintro (b|b)
    · left
      have v := (Nat.mul_lt_mul_of_pos_left b tp).trans_le xl
      rw [Nat.mul_add,sc,Nat.mul_comm T Q,←Nat.mul_add] at v
      exact Nat.lt_of_mul_lt_mul_left v
    · right
      have v := Nat.mul_lt_mul_of_pos_left b tp
      rw [Nat.mul_add,sc,Nat.mul_comm T Q] at v
      apply Nat.lt_of_mul_lt_mul_left (a:=Q)
      rw [Nat.mul_add];omega
  · rintro ⟨b,c⟩
    constructor
    · have v := xh.trans_lt (Nat.mul_lt_mul_of_pos_left b tp)
      rw [Nat.mul_add,sc,Nat.mul_comm T Q,←Nat.mul_add] at v
      exact Nat.lt_of_mul_lt_mul_left v
    · have v := Nat.mul_lt_mul_of_pos_left c tp
      rw [Nat.mul_add,sc,Nat.mul_comm T Q] at v
      apply Nat.lt_of_mul_lt_mul_left (a:=Q)
      rw [Nat.mul_add];omega

/-- All digits and all jumps through N, read from a single endpoint. No
    size assumption on the actual state relative to the restarted scale. -/
theorem Link.all_calibrated {p q : Path} {d m u : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    (a : Reads p u) (s : Survives u) (hu : u%18=9)
    (j N : ℕ) (l : d+j≤N) :
    let T := cost p (d+j)*(p.node N).scale
    let U := m*(cost p N*nextU^[N+1] u)
    let k := U/T
    let b := (U%T)
    let r := rowCut (q.kind j)
    let G := rowCenter (q.kind j) T (k%width (q.kind j))
    k = nextU^[d+j+1] u / (q.node j).scale ∧
    k%width (q.kind j) = q.digit j ∧
    ((¬Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧
      (G+T<r*b ∨ r*b+T<G)) ∨
    (Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧
      r*b<G+T ∧ G<r*b+T)) := by
  let t := d+j
  let x := nextU^[t+1] u
  let Q := (q.node j).scale
  let y := (q.node j).base
  let T := cost p t*(p.node N).scale
  let U := m*(cost p N*nextU^[N+1] u)
  let r := rowCut (q.kind j)
  let k := c j + m*rest p (u/18) t
  have e : x=y+Q*k := by
    unfold x t
    rw [p.rest_eq hu s a,val,h.scale j,h.base j]
    unfold y Q k t
    ring
  have base : val (q.node j) k=x := e.symm
  have v : Allowed (val (q.node j) k) := base.symm ▸ (show Allowed x from s _)
  have o : q.kind j=decide (val (q.node j) k%2=1) := by
    rw [base,←h.follows]
    exact a _
  have z := (q.move j).low_digit (q.good j) v o
  have ca := a.calibration s (by omega) (d+j) N l
  dsimp only at ca
  rw [h.scale j] at ca
  have lo : T*(x-1) ≤ Q*U := by
    refine ca.1.trans ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans ?_)
    unfold U Q
    exact le_of_eq (by ring)
  have hi : Q*U ≤ T*x := by
    refine le_trans ?_ ca.2
    unfold U Q
    exact le_of_eq (by ring)
  have pos : 0<T := Nat.mul_pos (p.cost_pos t)
    ((p.cost_pos N).trans_le (p.cost_scale N))
  obtain ⟨g,b,_⟩ := q.good j
  obtain ⟨kz,lo',hi'⟩ := remainder_bounds pos g b e lo hi
  have kd : x/Q=k := by
    have posQ : 0<Q := lt_of_lt_of_le (by decide : 0<2) (g.trans b.le)
    rw [e,Nat.add_mul_div_left _ _ posQ,Nat.div_eq_of_lt b,zero_add]
  have dig := congrArg (fun n => n%width (q.kind j)) kz
  have dd : U/T%width (q.kind j)=q.digit j := dig.trans z
  dsimp only
  refine ⟨kz.trans kd.symm,dd,?_⟩
  change (¬Tiny _ _ _ ∧
    (rowCenter (q.kind j) T (U/T%width (q.kind j))+T<r*(U%T) ∨
      r*(U%T)+T<rowCenter (q.kind j) T (U/T%width (q.kind j)))) ∨
    (Tiny _ _ _ ∧ r*(U%T)<rowCenter (q.kind j) T (U/T%width (q.kind j))+T ∧
    rowCenter (q.kind j) T (U/T%width (q.kind j))<r*(U%T)+T)
  rw [dd]
  have sc : T*rowCenter (q.kind j) Q (q.digit j) = Q*rowCenter (q.kind j) T (q.digit j) := by
    unfold rowCenter;ring
  have test := normalized (r:=r) pos sc lo' hi'
  rcases q.digit_cut j with ⟨hit,pair⟩|⟨quiet,pair⟩
  · exact Or.inl ⟨hit,test.1 pair⟩
  · exact Or.inr ⟨quiet,test.2 pair⟩

/-- The original 1/24 test is exactly a comparison between consecutive
    fractional parts {U/T} and {U/V}, with V=w*T. There are no ties. -/
theorem Link.phase_jump {p q : Path} {d m u : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    (a : Reads p u) (s : Survives u) (hu : u%18=9)
    (j N : ℕ) (l : d+j≤N) :
    let T := cost p (d+j)*(p.node N).scale
    let V := cost p (d+j+1)*(p.node N).scale
    let U := m*(cost p N*nextU^[N+1] u)
    let L := 24*width (q.kind j)*(U%T)
    let R := 24*(U%V)
    (¬Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧ (L+V<R ∨ R+V<L)) ∨
    (Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧ L<R+V ∧ R<L+V) := by
  have w : cost p (d+j+1)*(p.node N).scale =
      cost p (d+j)*(p.node N).scale*width (q.kind j) := by
    unfold cost
    rw [blockWidth,zero_add,h.follows]
    ring
  dsimp only
  rw [w,Nat.mod_mul (b:=width (q.kind j))]
  rcases (h.all_calibrated a s hu j N l).2.2 with ⟨hit,pair⟩|⟨quiet,pair⟩
  · refine Or.inl ⟨hit,?_⟩
    cases a : q.kind j <;>
      simp only [rowCut,rowCenter,width,a,Bool.false_eq_true,if_false,if_true] at pair ⊢ <;>
      omega
  · refine Or.inr ⟨quiet,?_⟩
    cases a : q.kind j <;>
      simp only [rowCut,rowCenter,width,a,Bool.false_eq_true,if_false,if_true] at pair ⊢ <;>
      omega

end Collatz.RestartStudy
