import Relaunch.JumpCount

/-! A bit bound for jumps in the lift of a single ordinary integer. -/
namespace Collatz.RestartStudy

/-- Number of one bits of a natural number. -/
def pop (k : ℕ) : ℕ := if k=0 then 0 else k%2+pop (k/2)
termination_by k
decreasing_by omega

theorem pop_step (k : ℕ) : pop k = k%2 + pop (k/2) := by
  by_cases t : k=0
  · rw [t];simp
  · rw [pop,if_neg t]

private theorem bit_cost {a : Bool} {d k : ℕ} (h : k%width a=d) :
    pop (k/width a) ≤ pop k ∧
      (0<d → pop (k/width a) < pop k) ∧
      (4<d → pop (k/width a)+2 ≤ pop k) := by
  cases a with
  | true =>
    change k%2=d at h
    change pop (k/2) ≤ _ ∧ (0<d → pop (k/2) < _) ∧ (4<d → pop (k/2)+2 ≤ _)
    have := pop_step k
    omega
  | false =>
    change k%8=d at h
    have t := pop_step (k/2)
    have u := pop_step (k/2/2)
    have v := pop_step k
    have r : k/2/2/2=k/8 := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
    rw [r] at u
    simp only [width,Bool.false_eq_true,if_false]
    omega

/-- Successive upper thresholds 2/25, 4/25, 8/25, 16/25. -/
def credit (x : Node) : ℕ :=
  if 25*x.base < 2*x.scale then 0 else
  if 25*x.base < 4*x.scale then 1 else
  if 25*x.base < 8*x.scale then 2 else
  if 25*x.base < 16*x.scale then 3 else 4

private theorem credit_max (x : Node) : credit x ≤ 4 := by
  unfold credit;split_ifs <;> omega

private theorem credit_zero {x : Node} (e : credit x=0) :
    25*x.base<2*x.scale := by
  unfold credit at e
  split_ifs at e; omega

private theorem credit_small {x : Node} (e : 25*x.base<16*x.scale) : credit x≤3 := by
  unfold credit;split_ifs <;> omega

private theorem zero_charge {x y : Node} {a : Bool} (h : Edge x y a 0) (good : Good x) (l : 27≤x.scale) :
    credit y≤credit x ∧ (¬Gentle x y a → credit y<credit x) := by
  have same : credit x=0 → Gentle x y a := by
    intro t
    have := credit_zero t
    unfold Gentle
    simp only [Edge,val,Nat.mul_zero,Nat.add_zero] at h
    cases a <;> simp only [Bool.false_eq_true,if_true,if_false] at h ⊢ <;> omega
  have bx := good.2.1
  have step : credit x>0 → credit y<credit x := by
    simp only [Edge,val,Nat.mul_zero,Nat.add_zero] at h
    unfold credit
    cases a <;> simp only [Bool.false_eq_true,if_true,if_false] at h <;> split_ifs <;> omega
  by_cases t : credit x=0
  · have z := credit_zero t
    have cy : credit y=0 := by
      simp only [Edge,val,Nat.mul_zero,Nat.add_zero] at h
      unfold credit
      cases a <;> simp only [Bool.false_eq_true,if_true,if_false] at h <;> rw [if_pos (by omega)]
    exact ⟨by omega,fun ne => (ne (same t)).elim⟩
  exact ⟨(step (by omega)).le,fun _ => step (by omega)⟩

theorem Edge.charge {x y : Node} {a : Bool} {d k : ℕ}
    (h : Edge x y a d) (good : Good x) (l : 27≤x.scale) (eq : k%width a=d) :
    4*pop (k/width a)+credit y≤4*pop k+credit x ∧
    (¬Gentle x y a → 4*pop (k/width a)+credit y<4*pop k+credit x) := by
  obtain ⟨s,t,u⟩ := bit_cost eq
  by_cases z : d=0
  · rw [z] at h
    obtain ⟨r,e⟩ := zero_charge h good l
    exact ⟨by omega,fun m => by have := e m;omega⟩
  have lt : 4*pop (k/width a)+credit y<4*pop k+credit x := by
    have := credit_max y
    by_cases b : credit x=0 ∧ d≤4
    · have r := credit_zero b.1
      have q : 25*y.base<16*y.scale := by
        simp only [Edge,val,width] at h
        cases a with
        | true =>
          simp only [if_true] at h
          rw [show d=1 by omega,Nat.mul_one] at h
          omega
        | false =>
          simp only [Bool.false_eq_true,if_false] at h
          have := Nat.mul_le_mul_left x.scale b.2
          omega
      have := credit_small q
      omega
    · omega
  exact ⟨lt.le,fun _ => lt⟩

theorem Jumps.spent {p : Path} {n M : ℕ} (h : Jumps p n M)
    (R : ℕ → ℕ) (step : ∀ i, R (i+1)≤R i ∧
      (¬Gentle (p.node i) (p.node (i+1)) (p.kind i) → R (i+1)<R i)) :
    n+R M≤R 0 := by
  have mono (i j : ℕ) (t : i≤j) : R j≤R i := by
    induction j,t using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (step j).1.trans ih
  induction n generalizing M with
  | zero => rw [Nat.zero_add];exact mono _ _ (by omega)
  | succ n ih =>
    obtain ⟨i,a,b,c⟩ := h
    have := ih b
    have := (step i).2 c
    have := mono (i+1) M (by omega)
    omega

theorem Path.pop_bound (p : Path) {u : ℕ} (hu : u%18=9) (s : Survives u)
    (same : ∀ i, p.kind i = decide (nextU^[i+1] u%2=1)) (M : ℕ) :
    ¬Jumps p (4*(pop (u/18)+1)) M := by
  let rem : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (u/18)
    (fun j k => k / width (p.kind j))
  have val_eq (i : ℕ) : nextU^[i+1] u=val (p.node i) (rem i) := by
    induction i with
    | zero =>
      rw [p.start]
      change nextU u=val root (u/18)
      unfold nextU val root
      simp only
      split <;> omega
    | succ i ih =>
      have a := s (i+1)
      have b := same i
      rw [ih] at a b
      have d := (p.move i).low_digit (p.good i) a b
      have e := ((p.move i).step (rem i/width (p.kind i))).2
      rw [←d,Nat.mod_add_div] at e
      rw [Function.iterate_succ_apply',ih]
      exact e
  let R (i : ℕ) := 4*pop (rem i)+credit (p.node i)
  have step (i : ℕ) : R (i+1)≤R i ∧
      (¬Gentle (p.node i) (p.node (i+1)) (p.kind i) → R (i+1)<R i) := by
    have a := s (i+1)
    have b := same i
    rw [val_eq] at a b
    exact (p.move i).charge (p.good i) (by have := (p.scale i).1;omega)
      ((p.move i).low_digit (p.good i) a b)
  intro j
  have q := j.spent R step
  have r : R 0=4*pop (u/18)+3 := by
    change 4*pop (u/18)+credit (p.node 0)=_
    rw [p.start,show credit root=3 by decide]
  omega

theorem lift_pop {u : ℕ} (hu : u%18=9) (s : Survives u) :
    ∃ p : Path, (∀ i, p.kind i = decide (nextU^[i+1] u%2=1)) ∧
      ∀ M, ¬Jumps p (4*(pop (u/18)+1)) M := by
  obtain ⟨p,h⟩ := every_branch (fun i => decide (nextU^[i+1] u%2=1))
  have t : ∀ i, p.kind i=decide (nextU^[i+1] u%2=1) := fun i => congrFun h i
  exact ⟨p,t,p.pop_bound hu s t⟩

theorem pop_split (k n : ℕ) :
    pop k = pop (k%2^n)+pop (k/2^n) := by
  induction n generalizing k with
  | zero => rw [pow_zero,Nat.mod_one,Nat.div_one,show pop 0=0 by rw [pop];simp,Nat.zero_add]
  | succ n ih =>
    rw [pow_succ',pop_step k,pop_step (k%(2*2^n)),Nat.mod_mul_right_mod,
      Nat.mod_mul_right_div_self,←Nat.div_div_eq_div_mul,ih (k/2),Nat.add_assoc]

theorem pop_quot (k i j : ℕ) (le : i≤j) : pop (k/2^j) ≤ pop (k/2^i) := by
  have := pop_split (k/2^i) (j-i)
  rw [Nat.div_div_eq_div_mul,←pow_add,Nat.add_sub_of_le le] at this
  omega

def rest (p : Path) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) k (fun j r => r/width (p.kind j))

theorem rest_quot (p : Path) (k j : ℕ) : ∃ l≤3*j, rest p k j=k/2^l := by
  induction j with
  | zero => exact ⟨0,le_rfl,by simp [rest]⟩
  | succ j ih =>
    obtain ⟨l,h,e⟩ := ih
    change ∃ m≤_, rest p k j/width (p.kind j)=_
    rw [e,Nat.div_div_eq_div_mul]
    cases p.kind j
    · exact ⟨l+3,by omega,by rw [pow_add];rfl⟩
    · exact ⟨l+1,by omega,by rw [pow_add];rfl⟩

theorem Path.rest_eq (p : Path) {u : ℕ} (hu : u%18=9) (s : Survives u)
    (same : ∀ i, p.kind i = decide (nextU^[i+1] u%2=1)) (i : ℕ) :
    nextU^[i+1] u=val (p.node i) (rest p (u/18) i) := by
  induction i with
  | zero =>
    rw [p.start]
    change nextU u=val root (u/18)
    unfold nextU val root
    simp only
    split <;> omega
  | succ i ih =>
    have a := s (i+1)
    have b := same i
    rw [ih] at a b
    have d := (p.move i).low_digit (p.good i) a b
    have e := ((p.move i).step (rest p (u/18) i/width (p.kind i))).2
    rw [←d,Nat.mod_add_div] at e
    rw [Function.iterate_succ_apply',ih]
    exact e

theorem Path.rest_digit (p : Path) {u : ℕ} (hu : u%18=9) (s : Survives u)
    (same : ∀ i, p.kind i = decide (nextU^[i+1] u%2=1)) (i : ℕ) :
    rest p (u/18) i % width (p.kind i) = p.digit i := by
  have a := s (i+1)
  have b := same i
  rw [p.rest_eq hu s same i] at a b
  exact (p.move i).low_digit (p.good i) a b

theorem Path.pop_low (p : Path) {u : ℕ} (hu : u%18=9) (s : Survives u)
    (same : ∀ i, p.kind i = decide (nextU^[i+1] u%2=1)) (M : ℕ) :
    ¬Jumps p (4*(pop ((u/18)%2^(3*M))+1)) M := by
  let R (i : ℕ) := 4*pop (rest p (u/18) i)+credit (p.node i)
  have step (i : ℕ) : R (i+1)≤R i ∧
      (¬Gentle (p.node i) (p.node (i+1)) (p.kind i) → R (i+1)<R i) := by
    exact (p.move i).charge (p.good i) (by have := (p.scale i).1;omega)
      (p.rest_digit hu s same i)
  intro j
  have q := j.spent R step
  have r : R 0=4*pop (u/18)+3 := by
    change 4*pop (u/18)+credit (p.node 0)=_
    rw [p.start,show credit root=3 by decide]
  rw [r] at q
  obtain ⟨l,h,e⟩ := rest_quot p (u/18) M
  unfold R at q
  rw [e] at q
  have := pop_quot (u/18) _ _ h
  have := pop_split (u/18) (3*M)
  omega

end Collatz.RestartStudy
