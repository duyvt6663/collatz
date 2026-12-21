import Relaunch.Mask

namespace Collatz.RestartStudy

/-- The real ratio is c/9 + 1/P with c in the six-element cycle. -/
def phase9 (x : Node) (c : ℕ) := 9*x.base=9+c*x.scale
def sixValues (c : ℕ) : Prop := c=4 ∨ c=2 ∨ c=1 ∨ c=5 ∨ c=7 ∨ c=8

private theorem transition {x y : Node} {d c : ℕ} (m : Edge x y true d)
    (g : Good x) (f : phase9 x c) (q : sixValues c) :
    ∃ c', sixValues c' ∧ phase9 y c' := by
  have h : d≤1 := Nat.le_of_lt_succ m.1
  unfold Edge val at m
  simp only [if_true] at m
  unfold Good at g
  unfold phase9 at f ⊢
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl <;>
    [refine ⟨2,by unfold sixValues; omega,?_⟩; refine ⟨1,by unfold sixValues; omega,?_⟩;
     refine ⟨5,by unfold sixValues; omega,?_⟩; refine ⟨7,by unfold sixValues; omega,?_⟩;
     refine ⟨8,by unfold sixValues; omega,?_⟩; refine ⟨4,by unfold sixValues; omega,?_⟩] <;>
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl <;>
    simp only [Nat.mul_zero,Nat.mul_one] at m <;> omega

/-- Cross-products comparing the two normalized ordinates at a single edge. -/
def BelowJump (p : Path) (D j : ℕ) : Prop :=
  let x := p.node j
  let y := p.node (j+1)
  let f := if p.kind j then 3 else 9
  D*(f*x.base) < D*y.base+y.scale ∧ D*y.base < D*(f*x.base)+y.scale

theorem Path.all_odd_loud (p : Path) (a : ∀ i, p.kind i=true) (j : ℕ) :
    ¬BelowJump p 10 j := by
  have six (i : ℕ) : ∃ c, sixValues c ∧ phase9 (p.node i) c := by
    induction i with
    | zero =>
      rw [p.start]
      exact ⟨4,by unfold sixValues;omega,by unfold phase9 root;decide⟩
    | succ i ih =>
      obtain ⟨c,o,z⟩ := ih
      have t := p.move i
      rw [a] at t
      exact transition t (p.good i) z o
  have t := p.move j
  rw [a] at t
  have l := (p.scale_bound j).1
  have g := (p.good j).2.2
  have h : p.digit j=0 ∨ p.digit j=1 := by
    have f : p.digit j < 2 := t.1
    omega
  have l' : 81 ≤ (p.node j).scale ∨ (p.node j)=root := by
    cases j with
    | zero => exact .inr p.start
    | succ j =>
      have : (3:ℕ)^1 ≤ 3^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact .inl (by omega)
  obtain ⟨c,o,z⟩ := six j
  unfold phase9 at z
  unfold Edge val at t
  unfold BelowJump
  simp only [a,if_true] at t ⊢
  rcases l' with big|root0
  · rcases o with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases h with h|h <;> rw [h] at t <;>
      simp only [Nat.mul_zero,Nat.mul_one] at t <;> omega
  · rw [root0] at t ⊢
    simp only [root] at t ⊢
    omega

theorem Path.odd_qualifies (p : Path) {N : ℕ}
    (a : ∀ i≥N, p.kind i=true) : ¬Maximal p := by
  rintro ⟨k,h⟩
  let i := k+N
  let v (n : ℕ) := (p.node (i+n)).scale+1-(p.node (i+n)).base
  have pos (n : ℕ) : 0<v n := by
    have := (p.good (i+n)).2.1
    unfold v;omega
  have m (n : ℕ) : 2*v (n+1)=3*v n := by
    have t := p.move (i+n)
    have e := h (i+n) (by unfold i;omega)
    rw [a _ (by unfold i;omega)] at t e
    have d : p.digit (i+n)=1 := by
      change p.digit (i+n)+1=2 at e
      omega
    rw [d] at t
    have x := (p.good (i+n)).2.1
    have y := (p.good (i+n+1)).2.1
    unfold Edge val at t
    simp only [if_true,Nat.mul_one] at t
    unfold v
    rw [←Nat.add_assoc]
    omega
  have mm (n : ℕ) : 2^n*v n = 3^n*v 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,mul_assoc,m,mul_left_comm,ih,pow_succ' 3,mul_assoc]
  let u := v 0
  have dv : 2^u ∣ v 0 :=
    ((show Nat.Coprime 2 3 by decide).pow u u).dvd_of_dvd_mul_left ⟨_,(mm u).symm⟩
  exact (Nat.lt_two_pow_self (n:=v 0)).not_ge (Nat.le_of_dvd (pos 0) dv)

theorem below_of_small {p : Path} {j D : ℕ}
    (l : D*(p.node j).base < (p.node j).scale)
    (r : D*(p.node (j+1)).base < (p.node (j+1)).scale) :
    BelowJump p D j := by
  have f := p.move j
  unfold BelowJump
  unfold Edge at f
  cases w : p.kind j <;> simp only [w,Bool.false_eq_true,if_false,if_true] at f ⊢
  · rw [mul_left_comm D 9];omega
  · rw [mul_left_comm D 3];omega

theorem all_odd_hidden (b L : ℕ) (l : 1≤b) :
    ∃ p q d, NextLaunch p q d ∧ ¬Maximal p ∧ ¬Maximal q ∧
      (∀ j, ¬BelowJump q 10 j) ∧
      (∀ j<L, BelowJump p (2^b) (d+j) ∧ p.digit (d+j)=0) := by
  obtain ⟨q,f⟩ := every_branch (fun _ => true)
  have a : ∀ i, q.kind i=true := fun i => congrFun f i
  obtain ⟨p,d,next,small,low⟩ := q.mask b L l
  have on : ∀ i≥d, p.kind i=true := by
    intro i le
    rw [show i=d+(i-d) by omega,next.1.1,a]
  refine ⟨p,q,d,next,p.odd_qualifies on,q.odd_qualifies (N:=0) (fun i _ => a i),
    q.all_odd_loud a,?_⟩
  intro j v
  refine ⟨below_of_small (small j v.le) ?_, low j v⟩
  rw [Nat.add_assoc]
  exact small _ v

end Collatz.RestartStudy
