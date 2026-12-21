import Relaunch.BackJump
import Relaunch.Bits

/-! A necessary two-date window for the final jump of each reading
    along one hypothetical surviving integer orbit. -/
namespace Collatz.RestartStudy

def Reads (p : Path) (u : ℕ) : Prop :=
  ∀ i, p.kind i = decide (nextU^[i+1] u%2=1)

def LastHit (q : Path) (j : ℕ) : Prop :=
  ¬Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧
    ∀ i>j, Tiny (q.node i) (q.node (i+1)) (q.kind i)

theorem Reads.bounds {p : Path} {u : ℕ} (a : Reads p u) (s : Survives u) (pos : 2≤u)
    (t : ℕ) :
    let W := 27*blockWidth p 0 t
    let P := (p.node t).scale
    let x := nextU^[t+1] u
    P*(nextU u-1) ≤ W*(x-1) ∧ W*x ≤ P*nextU u := by
  dsimp only
  induction t with
  | zero => simp [blockWidth,p.start,root]
  | succ t ih =>
    let x := nextU^[t+1] u
    let f := factor (p.kind t)
    let w := width (p.kind t)
    have g : 2≤x := le_trans pos (le_trans (Nat.le_add_right _ _) (s.increase pos (t+1)))
    have v : Allowed x := s _
    have e : p.kind t=decide (x%2=1) := a t
    have step : f*(x-1) ≤ w*(nextU x-1) ∧ w*nextU x ≤ f*x := by
      unfold f w
      unfold Allowed at v
      unfold factor width nextU
      rw [e]
      by_cases o : x%2=1 <;> simp only [o,decide_true,decide_false,if_true,if_false,
        Bool.false_eq_true] <;> omega
    have sc : (p.node (t+1)).scale=f*(p.node t).scale := by
      have ed := p.move t
      unfold Edge at ed
      unfold f factor
      split at ed <;> split <;> first | contradiction | exact ed.2.1
    rw [blockWidth,zero_add,sc,Function.iterate_succ_apply' nextU (t+1)]
    let W := 27*blockWidth p 0 t
    rw [←Nat.mul_assoc 27]
    change (f*(p.node t).scale)*(nextU u-1) ≤ W*w*(nextU x-1) ∧
      W*w*nextU x ≤ (f*(p.node t).scale)*nextU u
    rw [Nat.mul_assoc f,Nat.mul_assoc f,Nat.mul_assoc W,Nat.mul_assoc W]
    constructor
    · have u1 := Nat.mul_le_mul_left f ih.1
      rw [Nat.mul_left_comm f (27*_)] at u1
      exact u1.trans (Nat.mul_le_mul_left W step.1)
    · have u1 := Nat.mul_le_mul_left f ih.2
      rw [Nat.mul_left_comm f (27*_)] at u1
      exact (Nat.mul_le_mul_left W step.2).trans u1

def cost (p : Path) (t : ℕ) := 27*blockWidth p 0 t

theorem Path.cost_step (p : Path) (t : ℕ) :
    2*cost p t ≤ cost p (t+1) ∧ cost p (t+1) ≤ 8*cost p t := by
  unfold cost
  rw [blockWidth,←Nat.mul_assoc 27]
  unfold width
  split <;> omega

theorem Path.cost_pos (p : Path) (t : ℕ) : 0<cost p t := by
  have h : 0<blockWidth p 0 t := lt_of_lt_of_le (by positivity) (p.block_lower 0 t)
  unfold cost
  positivity

theorem Link.test {p q : Path} {d m u : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    (a : Reads p u) (s : Survives u) (hu : u%18=9)
    (j : ℕ) (fit : m*nextU u < cost p (d+j)) :
    (cost p (d+j) ≤ 12*(m*(nextU u-1)) →
      ¬Tiny (q.node j) (q.node (j+1)) (q.kind j)) ∧
    (21*(m*nextU u) < cost p (d+j) →
      Tiny (q.node j) (q.node (j+1)) (q.kind j)) := by
  let t := d+j
  let x := nextU^[t+1] u
  let Q := (q.node j).scale
  have qp : 0<Q := by have := (q.good j).2.1;unfold Q;omega
  have lohi := a.bounds s (by omega) (d+j)
  dsimp only at lohi
  rw [h.scale j,Nat.mul_comm m,Nat.mul_assoc Q,Nat.mul_assoc Q] at lohi
  change Q*(m*(nextU u-1)) ≤ cost p t*(x-1) ∧ cost p t*x ≤ Q*(m*nextU u) at lohi
  have small : x<Q := by
    have b := lohi.2.trans_lt (Nat.mul_lt_mul_of_pos_left fit qp)
    rw [Nat.mul_comm Q] at b
    exact Nat.lt_of_mul_lt_mul_left b
  have exactBase : x=(q.node j).base := by
    let r := rest p (u/18) t
    have eq : x=(q.node j).base+Q*(c j+m*r) := by
      unfold x t
      rw [p.rest_eq hu s a,val,h.scale j,h.base j]
      unfold r t Q
      ring
    have z : c j+m*r=0 := by
      by_contra! bad
      have := Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero bad)
      omega
    rw [eq,z,mul_zero,add_zero]
  have base : val (q.node j) 0=x := by rw [val,mul_zero,add_zero,exactBase]
  have v : Allowed (val (q.node j) 0) := base.symm ▸ (show Allowed x from s _)
  have o : q.kind j=decide (val (q.node j) 0%2=1) := by
    rw [base,←h.follows]
    exact a _
  have z := (q.move j).low_digit (q.good j) v o
  rw [Nat.zero_mod] at z
  have e := q.move j
  rw [←z] at e
  have g := (q.good j).1
  constructor
  · intro low
    have f := Nat.mul_le_mul_left Q low
    rw [Nat.mul_left_comm Q,Nat.mul_comm Q (cost p _)] at f
    have v := f.trans (Nat.mul_le_mul_left 12 lohi.1)
    rw [Nat.mul_left_comm 12] at v
    have b := Nat.le_of_mul_le_mul_left v (p.cost_pos t)
    rw [exactBase] at b
    unfold Q at b
    cases o' : q.kind j <;>
      simp only [Edge,val,Tiny,o',mul_zero,add_zero,Bool.false_eq_true,if_false,if_true] at e ⊢ <;>
      omega
  · intro high
    have f := Nat.mul_lt_mul_of_pos_left high qp
    rw [Nat.mul_left_comm Q,Nat.mul_comm Q (cost p _)] at f
    have v := lt_of_le_of_lt (Nat.mul_le_mul_left 21 lohi.2) f
    rw [Nat.mul_left_comm 21] at v
    have b := Nat.lt_of_mul_lt_mul_left v
    rw [exactBase] at b
    unfold Q at b
    cases o' : q.kind j <;>
      simp only [Edge,val,Tiny,o',mul_zero,add_zero,Bool.false_eq_true,if_false,if_true] at e ⊢ <;>
      omega

theorem Path.cost_scale (p : Path) (t : ℕ) : cost p t ≤ (p.node t).scale := by
  induction t with
  | zero => rw [p.start];exact le_rfl
  | succ i ih =>
    have e := p.move i
    unfold cost at *
    rw [blockWidth,zero_add,←Nat.mul_assoc 27]
    cases o : p.kind i <;>
      simp only [Edge,width,o,Bool.false_eq_true,if_true,if_false] at e ⊢ <;> omega

theorem Path.cost_mono (p : Path) : Monotone (cost p) :=
  monotone_nat_of_le_succ (fun i => by have := p.cost_step i;omega)

/-- Locate the final jump using only the starting value, multiplier and
    cumulative widths. The edge just before crossing is always a jump.
    Only the next edge could still jump. -/
theorem Link.two_dates {p q : Path} {d m u : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    (a : Reads p u) (s : Survives u) (hu : u%18=9) :
    ∃ j, cost p (d+j) ≤ 12*(m*(nextU u-1)) ∧
      12*(m*(nextU u-1)) < cost p (d+j+1) ∧
      ¬Tiny (q.node j) (q.node (j+1)) (q.kind j) ∧
      (LastHit q j ∨ LastHit q (j+1)) := by
  let B := 12*(m*(nextU u-1))
  have x : 13 ≤ nextU u := by rw [nextU,if_pos (by omega)];omega
  have start : cost p d ≤ B := by
    have e := h.scale 0
    rw [q.start,Nat.add_zero] at e
    change (p.node d).scale=m*27 at e
    have := Nat.mul_le_mul_left m (show 27 ≤ 12*(nextU u-1) by omega)
    rw [Nat.mul_left_comm m] at this
    exact (p.cost_scale d).trans (e.le.trans this)
  have reaches : ∃ i, B < cost p (d+i) := by
    refine ⟨B,?_⟩
    have b := lt_of_lt_of_le (Nat.lt_two_pow_self (n:=d+B)) (p.block_lower 0 (d+B))
    unfold cost
    omega
  let j := Nat.find reaches - 1
  have high : B < cost p (d+j+1) := by
    have gt : Nat.find reaches ≠ 0 := by
      intro e
      have b := Nat.find_spec reaches
      rw [e,add_zero] at b
      omega
    rw [show d+j+1=d+Nat.find reaches by unfold j;omega]
    exact Nat.find_spec reaches
  have low : cost p (d+j) ≤ B := by
    by_cases v : Nat.find reaches=0
    · simpa [j,v] using start
    · exact le_of_not_gt (Nat.find_min reaches (show j<Nat.find reaches by unfold j;omega))
  have fit : m*nextU u < cost p (d+j) := by
    have := Nat.mul_le_mul_left m (show 9*nextU u ≤ 12*(nextU u-1) by omega)
    rw [Nat.mul_left_comm m,Nat.mul_left_comm m 12] at this
    have := (p.cost_step (d+j)).2
    unfold B at high
    omega
  have hit := (h.test a s hu j fit).1 low
  have later (i : ℕ) (l : j+1 < i) : Tiny (q.node i) (q.node (i+1)) (q.kind i) := by
    have b := (p.cost_step (d+j+1)).1.trans
      (p.cost_mono (show d+j+1+1≤d+i by omega))
    have r := Nat.mul_le_mul_left m (show 21*nextU u ≤ 24*(nextU u-1) by omega)
    rw [Nat.mul_left_comm m,Nat.mul_left_comm m 24] at r
    unfold B at high
    exact (h.test a s hu i (by omega)).2 (by omega)
  refine ⟨j,low,high,hit,?_⟩
  by_cases next : Tiny (q.node (j+1)) (q.node (j+1+1)) (q.kind (j+1))
  · left
    refine ⟨hit,fun i l => ?_⟩
    rcases eq_or_lt_of_le (show j+1 ≤ i by omega) with rfl|gt
    · exact next
    · exact later i gt
  · exact .inr ⟨next,later⟩

end Collatz.RestartStudy
