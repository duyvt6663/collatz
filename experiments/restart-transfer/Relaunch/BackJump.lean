import Relaunch.ChainLink

/-! A quantitative transfer for a large jump on a restarted branch.
    The delay uses the binary width consumed before that edge. -/
namespace Collatz.RestartStudy
open private tiny_center same_center from Relaunch.DigitLift

/-- Absolute error from center a/7, scaled by seven times the node scale.
    The extra seven absorbs the additive term in the odd row. -/
def err (x : Node) (a : ℕ) :=
  (7*x.base-a*x.scale)+(a*x.scale-7*x.base)+7

def factor (s : Bool) : ℕ := if s then 3 else 9

def blockWidth (p : Path) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => blockWidth p i n * width (p.kind (i+n))

def markAt (p : Path) (j : ℕ) := center (p.kind j) (p.digit j)

theorem Edge.error_contract {x y : Node} {s : Bool} {t : ℕ} (e : Edge x y s t) :
    width s * err y (center s t) ≤ factor s * err x (center s t) := by
  cases s with
  | true =>
    simp only [Edge,val,width,if_true] at e
    simp only [width,err,center,factor,if_true]
    rcases show t=0 ∨ t=1 by omega with a|a <;> rw [a] at e ⊢ <;>
      simp only [mul_zero,mul_one,zero_mul] at e ⊢ <;> omega
  | false =>
    simp only [Edge,val,Bool.false_eq_true,if_false] at e
    simp only [width,err,center,factor,Bool.false_eq_true,if_false]
    rw [e.2.1,mul_left_comm t 9,mul_comm t x.scale]
    omega

theorem Edge.error_start {x y : Node} {s : Bool} {t : ℕ} (e : Edge x y s t)
    (big : 113≤x.scale) (h : Tiny x y s) :
    3*err x (center s t)<2*x.scale := by
  unfold Tiny at h
  unfold Edge val width at e
  cases s
  · simp only [Bool.false_eq_true,if_false] at e h
    simp only [err,center,Bool.false_eq_true,if_false,mul_comm t x.scale];omega
  · simp only [if_true] at e h
    simp only [err,center,if_true]
    rcases show t=0 ∨ t=1 by omega with a|a <;> rw [a] at e ⊢ <;>
      simp only [mul_zero,mul_one,zero_mul] at e ⊢ <;> omega

theorem Path.error_end (p : Path) {i n : ℕ} (big : 113≤(p.node i).scale)
    (t : ∀ j, i≤j → j≤ i+n → Tiny (p.node j) (p.node (j+1)) (p.kind j)) :
    3*blockWidth p i n*err (p.node (i+n)) (markAt p (i+n)) < 2*(p.node (i+n)).scale := by
  induction n with
  | zero =>
    rw [blockWidth,mul_one]
    exact (p.move i).error_start big (t i le_rfl le_rfl)
  | succ n ih =>
    have b := ih (fun j l u => t j l (by omega))
    have e := p.move (i+n)
    have g := p.move (i+n+1)
    have large (k : ℕ) (l : i≤k) : 113≤(p.node k).scale := by
      induction k,l using Nat.le_induction with
      | base => exact big
      | succ k _ ik =>
        have v := p.move k
        unfold Edge at v
        split at v <;> omega
    have h := (tiny_center e (t _ (by omega) (by omega)) (by have := large (i+n) (by omega);omega)).2
    have r := (tiny_center g (t _ (by omega) (by omega)) (by have := large (i+n+1) (by omega);omega)).1
    have same : markAt p (i+n)=markAt p (i+n+1) := same_center h r
    have pos : 0<factor (p.kind (i+n)) := by unfold factor;split <;> decide
    have sc : (p.node (i+n+1)).scale=factor (p.kind (i+n))*(p.node (i+n)).scale := by
      unfold Edge at e
      unfold factor
      split at e <;> split <;> first | contradiction | exact e.2.1
    rw [blockWidth,←Nat.add_assoc,←same,sc,←Nat.mul_assoc 3,mul_assoc]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ e.error_contract)
    rw [mul_left_comm,mul_left_comm 2]
    exact Nat.mul_lt_mul_of_pos_left b pos

theorem Link.refocus {p q : Path} {d m : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    (i : ℕ) (small : 3*err (p.node (d+i)) (markAt p (d+i)) < (q.node i).scale) :
    Tiny (q.node i) (q.node (i+1)) (q.kind i) := by
  let a := m*markAt p (d+i)
  let b := 7*c i
  let y := q.node i
  have bg : Good y := q.good i
  have near : 3*((7*y.base+b*y.scale-a*y.scale)+(a*y.scale-(7*y.base+b*y.scale))+7)
      < y.scale := by
    dsimp [a,b,y]
    unfold err at small
    rw [h.base i,h.scale i] at small
    rw [Nat.mul_add 7, Nat.mul_comm (q.node i).scale (c i), ←Nat.mul_assoc 7,
      ←Nat.mul_assoc (markAt _ _),Nat.mul_comm (markAt _ _) m] at small
    exact small
  have le : b≤a := by
    by_contra! bad
    have v := Nat.mul_le_mul_right y.scale (show a+1≤b by omega)
    rw [Nat.add_mul,one_mul] at v
    omega
  have up : a≤b+7 := by
    by_contra! bad
    have v := Nat.mul_le_mul_right y.scale (show b+8≤a by omega)
    rw [Nat.add_mul] at v
    unfold Good at bg
    omega
  have t := h.balance i
  have e := q.move i
  have g := (p.move (d+i)).1
  have j : a=7*(c i)+markAt q i := by
    unfold a markAt center
    rw [h.follows i]
    change p.digit (d+i)<width (p.kind (d+i)) at g
    rw [h.follows i] at g
    unfold a markAt center at le up
    rw [h.follows i] at le up
    unfold b at le up
    have f : q.digit i < width (q.kind i) := e.1
    cases k : q.kind i <;>
      simp only [k,width,Bool.false_eq_true,if_false,if_true] at le up t f g ⊢
    · omega
    · rw [Nat.mul_left_comm m 7] at le up ⊢; omega
  have bound : 3*err y (markAt q i)<y.scale := by
    rw [j,Nat.add_mul] at near
    unfold err
    unfold b at near
    omega
  unfold Tiny
  unfold err y markAt center at bound
  unfold Edge val width at e
  cases k : q.kind i <;>
    simp only [k,Bool.false_eq_true,if_false,if_true] at e bound ⊢
  · rw [mul_comm (q.digit i) (q.node i).scale] at bound
    omega
  · rcases show q.digit i=0 ∨ q.digit i=1 by omega with u|u <;>
      rw [u] at e bound <;> simp only [zero_mul,mul_one,mul_zero] at e bound <;> omega

/-- If the original ratios stay quiet long enough, a restart must
    eventually be quiet on that same physical interval. -/
theorem Link.backward {p q : Path} {d m : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    {i n j : ℕ} (align : i+n=d+j) (large : 113≤(p.node i).scale)
    (wide : 2*m ≤ blockWidth p i n)
    (jump : ¬Tiny (q.node j) (q.node (j+1)) (q.kind j)) :
    ∃ k, i≤k ∧ k≤d+j ∧ ¬Tiny (p.node k) (p.node (k+1)) (p.kind k) := by
  by_contra! quiet
  have e := p.error_end (n:=n) large (fun k l u => quiet k l (by omega))
  rw [align,h.scale j] at e
  have b := lt_of_le_of_lt (Nat.mul_le_mul_right (err (p.node (d+j)) (markAt p (d+j)))
    (Nat.mul_le_mul_left 3 wide)) e
  have t : (2*m)*(3*err (p.node (d+j)) (markAt p (d+j))) < (2*m)*(q.node j).scale := by
    rw [mul_left_comm (2*m) 3, mul_assoc 2 m (q.node j).scale, ←mul_assoc 3]
    exact b
  exact jump (h.refocus j (Nat.lt_of_mul_lt_mul_left t))

theorem Path.block_lower (p : Path) (i n : ℕ) : 2^n≤blockWidth p i n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [blockWidth,pow_succ]
    exact Nat.mul_le_mul ih (by unfold width;split <;> decide)

theorem Path.block_split (p : Path) (i n j : ℕ) :
    blockWidth p i (n+j)=blockWidth p i n * blockWidth p (i+n) j := by
  induction j with
  | zero => simp [blockWidth]
  | succ j ih =>
    rw [←Nat.add_assoc,blockWidth,ih,blockWidth.eq_2]
    simp only [Nat.add_assoc,Nat.mul_assoc]

/-- A prefix of n rows has scale growth at most (3/2)^n
    times the product of its binary widths. -/
theorem Path.scale_cost (p : Path) (i n : ℕ) :
    2^n*(p.node (i+n)).scale ≤ 3^n*blockWidth p i n*(p.node i).scale := by
  induction n with
  | zero => simp [blockWidth]
  | succ n ih =>
    have e := p.move (i+n)
    have a : 2*(p.node (i+n+1)).scale ≤
        3*width (p.kind (i+n))*(p.node (i+n)).scale := by
      unfold Edge at e
      cases k : p.kind (i+n) <;>
        simp only [k,width,Bool.false_eq_true,if_false,if_true] at e ⊢ <;> omega
    rw [←Nat.add_assoc,blockWidth,pow_succ,pow_succ,mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ a)
    rw [mul_left_comm (2^n)]
    exact le_trans (Nat.mul_le_mul_left _ ih) (le_of_eq (by ring))

theorem Path.scale_start (p : Path) (i : ℕ) :
    113≤(p.node (i+2)).scale ∧ (p.node i).scale≤9^i*27 := by
  have u (k : ℕ) : 3*(p.node k).scale ≤ (p.node (k+1)).scale ∧
      (p.node (k+1)).scale ≤ 9*(p.node k).scale := by
    have e := p.move k
    unfold Edge at e
    split at e <;> omega
  constructor
  · have := (u i).1
    have := (u (i+1)).1
    have := (p.scale i).1
    change 113 ≤ (p.node (i+1+1)).scale
    omega
  · induction i with
    | zero => rw [p.start];decide
    | succ i ih =>
      rw [pow_succ',mul_assoc]
      exact (u i).2.trans (Nat.mul_le_mul_left _ ih)

theorem Link.bit_budget {p q : Path} {d m : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (j : ℕ) :
    m*2^(d+j)≤3^d * blockWidth p 0 (d+j) := by
  have a := p.scale_cost 0 d
  have g := h.scale 0
  rw [Nat.add_zero,q.start] at g
  rw [Nat.zero_add,g,p.start] at a
  have e : 2^d*(m*27)≤3^d*blockWidth p 0 d*27 := a
  rw [←mul_assoc,mul_comm (2^d) m] at e
  have up := Nat.le_of_mul_le_mul_right e (by decide)
  rw [pow_add,p.block_split,Nat.zero_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul up (q.block_lower 0 j |>.trans (by
    have same (k : ℕ) : blockWidth q 0 k=blockWidth p d k := by
      induction k with
      | zero => rfl
      | succ k ih => rw [blockWidth,blockWidth,ih,Nat.zero_add,h.follows k]
    exact (same j).le))

/-- A jump on any reading whose age exceeds the original bit budget
    must leave a jump on the original path after date i. -/
theorem Link.after {p q : Path} {d m : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    {i j : ℕ} (large : 113≤(p.node i).scale)
    (wide : 2*blockWidth p 0 i*m ≤ blockWidth p 0 (d+j))
    (jump : ¬Tiny (q.node j) (q.node (j+1)) (q.kind j)) :
    ∃ k, i≤k ∧ k≤d+j ∧ ¬Tiny (p.node k) (p.node (k+1)) (p.kind k) := by
  have pos (a b : ℕ) : 0<blockWidth p a b := lt_of_lt_of_le (by positivity) (p.block_lower a b)
  have l : i≤d+j := by
    by_contra! bad
    have e : blockWidth p 0 (d+j)≤blockWidth p 0 i := by
      conv_rhs => rw [show i=d+j+(i-(d+j)) by omega,p.block_split]
      exact Nat.le_mul_of_pos_right _ (pos _ _)
    have g := Nat.le_mul_of_pos_right (2*blockWidth p 0 i) h.pos
    have := pos 0 i
    omega
  have e := p.block_split 0 i (d+j-i)
  rw [Nat.add_sub_of_le l,Nat.zero_add] at e
  rw [e,mul_comm 2, mul_assoc] at wide
  exact h.backward (Nat.add_sub_of_le l) large (Nat.le_of_mul_le_mul_left wide (pos _ _)) jump

def LateJumps (p : Path) : Prop :=
  ∀ R : ℕ, ∃ q d j, Restart p q d ∧ 0<d ∧ R*3^d ≤ 2^(d+j) ∧
    ¬Tiny (q.node j) (q.node (j+1)) (q.kind j)

theorem Path.transfer (p : Path) (e : LateJumps p) (N : ℕ) :
    ∃ k≥N, ¬Tiny (p.node k) (p.node (k+1)) (p.kind k) := by
  let R := 2 * blockWidth p 0 (N+2)
  obtain ⟨q,d,j,r,_,t,jump⟩ := e R
  obtain ⟨m,c,h⟩ := r.link
  have w : R*m ≤ blockWidth p 0 (d+j) := by
    have b := le_trans (Nat.mul_le_mul_left m t) (h.bit_budget j)
    rw [←mul_assoc,mul_comm m R,mul_comm (3^d)] at b
    exact Nat.le_of_mul_le_mul_right b (by positivity)
  obtain ⟨k,a,_,v⟩ := h.after (p.scale_start N).1 w jump
  exact ⟨k,by omega,v⟩

theorem Restart.pull_recurrence {p q : Path} {d : ℕ} (r : Restart p q d)
    (pos : 0<d)
    (jumps : ∀ N, ∃ j≥N, ¬Tiny (q.node j) (q.node (j+1)) (q.kind j))
    (B : ℕ) : ∃ k≥B, ¬Tiny (p.node k) (p.node (k+1)) (p.kind k) := by
  apply p.transfer _ B
  intro R
  obtain ⟨j,ge,h⟩ := jumps (R*3^d)
  exact ⟨q,d,j,r,pos,le_trans (by omega : R*3^d ≤ d+j) Nat.lt_two_pow_self.le,h⟩

end Collatz.RestartStudy
