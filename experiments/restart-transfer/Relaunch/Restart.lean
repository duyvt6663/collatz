import Relaunch.DigitLift

/-! Restart at the original root or immediately after BA. Every row sequence admits a lift. -/
namespace Collatz.RestartStudy

def Follows (p q : Path) (d : ℕ) := ∀ j, p.kind (d+j)=q.kind j

/-- Relaunch at date zero or just after an even row followed by an odd row.
    The new path has its own initial node (13,27). -/
def Restart (p q : Path) (d : ℕ) : Prop :=
  Follows p q d ∧ (d=0 ∨ ∃ i, d=i+2 ∧ p.kind i=false ∧ p.kind (i+1)=true)

theorem Restart.refl (p : Path) : Restart p p 0 :=
  ⟨fun j => by simp,Or.inl rfl⟩

theorem Restart.trans {p q r : Path} {a b : ℕ}
    (h : Restart p q a) (g : Restart q r b) : Restart p r (a+b) := by
  constructor
  · intro j
    rw [Nat.add_assoc,h.1,g.1]
  · rcases g.2 with u|⟨i,t,e,f⟩
    · rw [u,Nat.add_zero];exact h.2
    · exact .inr ⟨a+i,by omega,(h.1 i).trans e,by rw [Nat.add_assoc,h.1];exact f⟩

theorem Path.scale_bound (p : Path) (j : ℕ) :
    27*3^j ≤ (p.node j).scale ∧ (p.node j).scale ≤ 27*16^j := by
  induction j with
  | zero => rw [p.start];decide
  | succ j ih =>
    have e := p.move j
    unfold Edge at e
    rw [pow_succ,pow_succ,←Nat.mul_assoc,←Nat.mul_assoc 27 (16^j)]
    split at e <;> omega

theorem Edge.low_digit {x y : Node} {a : Bool} {d k : ℕ}
    (h : Edge x y a d) (g : Good x) (s : Allowed (val x k))
    (e : a=decide (val x k%2=1)) : k%width a=d := by
  have cp : Nat.Coprime x.scale 2 := Nat.coprime_two_right.mpr ⟨x.scale/2,by have := g.2.2; omega⟩
  have q : Nat.Coprime (width a) x.scale := by
    cases a
    · exact (cp.pow_right 3).symm
    · exact cp.symm
  have m : val x k ≡ val x d [MOD width a] := by
    unfold Nat.ModEq
    unfold Allowed at s
    unfold Edge at h
    cases a <;> simp [width] at e h ⊢ <;> omega
  have r := Nat.ModEq.cancel_left_of_coprime q (Nat.ModEq.add_left_cancel' x.base m)
  unfold Nat.ModEq at r
  exact r.trans (Nat.mod_eq_of_lt h.1)

theorem Edge.row {x y : Node} {a : Bool} {d : ℕ} (e : Edge x y a d) (k : ℕ) :
    a = decide (val x (d+width a*k)%2=1) := by
  have h := e.step k
  unfold Edge at e
  unfold val width
  unfold val at e
  cases a
  · simp only [Bool.false_eq_true,if_false] at e ⊢
    rw [Nat.mul_add,Nat.mul_left_comm x.scale 8]
    symm; apply decide_eq_false
    omega
  · simp only [if_true] at e ⊢
    rw [Nat.mul_add,Nat.mul_left_comm x.scale 2]
    symm; apply decide_eq_true
    omega

theorem Path.through (p : Path) (j k : ℕ) :
    ∃ u, u%18=9 ∧ nextU^[j+1] u=val (p.node j) k ∧
      (∀ i, i≤j → Allowed (nextU^[i] u)) ∧
      ∀ i, i<j → p.kind i=decide (nextU^[i+1] u%2=1) := by
  induction j generalizing k with
  | zero =>
    obtain ⟨u,h,g,t⟩ := p.prefix 0 k
    exact ⟨u,h,g,t,fun _ a => by omega⟩
  | succ j ih =>
    obtain ⟨u,h,g,t,b⟩ := ih (p.digit j+width (p.kind j)*k)
    have e := (p.move j).step k
    refine ⟨u,h,?_,?_,?_⟩
    · rw [Function.iterate_succ_apply',g,e.2]
    · intro i l
      rcases lt_or_eq_of_le l with a|a
      · exact t i (by omega)
      · rw [a,g];exact e.1
    · intro i l
      rcases lt_or_eq_of_le (show i≤j by omega) with a|a
      · exact b i a
      · rw [a,g];exact (p.move j).row k

private theorem edge_exists {x : Node} (h : Good x) (a : Bool) :
    ∃ y d, Edge x y a d := by
  have odd := h.2.2
  cases a with
  | true =>
    let d := if x.base%2=1 then 0 else 1
    have t : d=0 ∨ d=1 := by unfold d;split <;> omega
    have u : val x d%2=1 := by
      unfold d val
      split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega
    refine ⟨choose x true d,d,by change d<2;omega,?_⟩
    simp only [choose,if_true,nextU,u]
    exact ⟨trivial,by omega⟩
  | false =>
    have co : Nat.Coprime x.scale 8 := by
      have c : Nat.Coprime x.scale 2 := by
        rw [Nat.coprime_two_right]
        exact ⟨x.scale/2,by omega⟩
      exact c.pow_right 3
    obtain ⟨w,hw,hv⟩ := Nat.chineseRemainder co 0 (8-x.base%8)
    obtain ⟨d,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hw
    have r : val x (d%8)%8=0 := by
      have e : d%8 ≡ d [MOD 8] := by simp [Nat.ModEq]
      have z := (e.mul_left x.scale).trans hv
      unfold val
      unfold Nat.ModEq at z
      omega
    refine ⟨choose x false (d%8),d%8,Nat.mod_lt _ (by decide : 0<8),?_⟩
    simp only [choose,Bool.false_eq_true,if_false,nextU,
      if_neg (show val x (d%8)%2≠1 by omega)]
    exact ⟨trivial,by omega⟩

theorem every_branch (a : ℕ → Bool) :
    ∃ p : Path, p.kind=a := by
  classical
  let go (x : {x : Node // Good x}) (k : ℕ) :=
    Classical.choose (edge_exists x.2 (a k))
  have hit (x : {x : Node // Good x}) (k : ℕ) :
      ∃ d, Edge x.1 (go x k) (a k) d := Classical.choose_spec (edge_exists x.2 (a k))
  let f (x : {x : Node // Good x}) (k : ℕ) : {y : Node // Good y} :=
    ⟨go x k,(Classical.choose_spec (hit x k)).good x.2⟩
  let y : ℕ → {x : Node // Good x} := Nat.rec ⟨root,root_good⟩ (fun k x => f x k)
  exact ⟨⟨fun j => (y j).1,a,fun j => Classical.choose (hit (y j) j),rfl,
    fun j => Classical.choose_spec (hit (y j) j)⟩,rfl⟩

end Collatz.RestartStudy
