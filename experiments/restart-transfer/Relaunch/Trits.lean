import Relaunch.ChainLink

/-! Transfer jumps to disjoint three-trit windows of the original integer. -/
namespace Collatz.RestartStudy

def ActiveTrits (x P : ℕ) := P ≤ 27*(x%P) ∧ 27*(x%P)<26*P

def ThreeOnes (x P : ℕ) := 13*P ≤ 27*(x%P) ∧ 27*(x%P)<14*P

theorem Edge.small_extremes {x y : Node} {a : Bool} {d : ℕ} (h : Edge x y a d)
    (g : Good x) (v : Good y) (hi : 27≤x.scale)
    (lx : ¬ActiveTrits x.base x.scale) (ly : ¬ActiveTrits y.base y.scale) :
    Tiny x y a := by
  unfold ActiveTrits at lx ly
  rw [Nat.mod_eq_of_lt g.2.1] at lx
  rw [Nat.mod_eq_of_lt v.2.1] at ly
  have z : d≤7 := by have t:=h.1; unfold width at t;split at t <;> omega
  have l := Nat.mul_le_mul_left x.scale z
  unfold Good at g v
  unfold Edge val width at h
  unfold Tiny
  cases a with
  | true =>
    simp only [if_true] at h ⊢
    have t := Nat.mul_le_mul_left x.scale (show d≤1 by omega)
    rw [mul_one] at t
    omega
  | false => simp only [Bool.false_eq_true,if_false] at h ⊢; omega

theorem Edge.ones_jump {x y : Node} {a : Bool} {d : ℕ} (h : Edge x y a d)
    (g : Good x) (hi : 27≤x.scale) (t : ThreeOnes x.base x.scale) :
    ¬Tiny x y a := by
  unfold ThreeOnes at t
  rw [Nat.mod_eq_of_lt g.2.1] at t
  unfold Tiny Edge val width at *
  cases a with
  | true =>
    simp only [if_true] at h ⊢
    rcases (show d=0 ∨ d=1 by omega) with l|l <;> rw [l] at h <;>
      simp only [Nat.mul_zero,Nat.mul_one] at h <;> omega
  | false =>
    simp only [Bool.false_eq_true,if_false] at h ⊢
    rcases (show d≤3 ∨ 4≤d by omega) with l|l <;>
      have := Nat.mul_le_mul_left x.scale l <;> omega

theorem Link.residue {p q : Path} {d m : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (i : ℕ) :
    (p.node (d+i)).base % (q.node i).scale=(q.node i).base := by
  rw [h.base,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (q.good i).2.1]

theorem Link.trits {p q : Path} {d m : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (i : ℕ)
    (j : ¬Tiny (q.node i) (q.node (i+1)) (q.kind i)) :
    ActiveTrits (p.node (d+i)).base (q.node i).scale ∨
    ActiveTrits (p.node (d+i+1)).base (q.node (i+1)).scale := by
  rw [Nat.add_assoc d i 1]
  simp only [ActiveTrits,h.residue]
  by_contra! bad
  apply j
  apply (q.move i).small_extremes (q.good i) (q.good (i+1))
    (by have := (q.scale i).1;omega)
  · unfold ActiveTrits; rw [Nat.mod_eq_of_lt (q.good i).2.1]; omega
  · unfold ActiveTrits; rw [Nat.mod_eq_of_lt (q.good (i+1)).2.1]; omega

theorem Link.ones_jump {p q : Path} {d m : ℕ} {c : ℕ → ℕ}
    (h : Link p q d m c) (i : ℕ)
    (t : ThreeOnes (p.node (d+i)).base (q.node i).scale) :
    ¬Tiny (q.node i) (q.node (i+1)) (q.kind i) := by
  unfold ThreeOnes at t
  rw [h.residue] at t
  apply (q.move i).ones_jump (q.good i) (by have := (q.scale i).1;omega)
  unfold ThreeOnes; rw [Nat.mod_eq_of_lt (q.good i).2.1];exact t

def ternaryTime (p : Path) : ℕ → ℕ
  | 0 => 0
  | n+1 => ternaryTime p n + if p.kind n then 1 else 2

theorem trit_scale (p : Path) (n : ℕ) :
    (p.node n).scale = 27*3^(ternaryTime p n) := by
  induction n with
  | zero => rw [p.start,ternaryTime];decide
  | succ n ih =>
    have t := p.move n
    rw [ternaryTime]
    cases k : p.kind n <;>
      simp only [Edge,k,Bool.false_eq_true,if_true,if_false] at t ⊢ <;>
      rw [t.2.1,ih,pow_add] <;> ring

theorem time_later (p : Path) (i j : ℕ) :
    ternaryTime p i ≤ ternaryTime p (i+j) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [←Nat.add_assoc,ternaryTime];omega

theorem spaced_scales {p q : Path} {d : ℕ} (h : Restart p q d) (pos : 0<d)
    (n : ℕ) : ternaryTime q n+3 ≤ ternaryTime p (d+n) := by
  induction n with
  | zero =>
    rcases h.2 with e|⟨i,e,b,a⟩
    · omega
    · rw [Nat.add_zero,e,ternaryTime.eq_1,ternaryTime.eq_2,ternaryTime.eq_2,a,b]
      simp
  | succ n ih =>
    rw [←Nat.add_assoc d n 1,ternaryTime.eq_2,ternaryTime.eq_2,h.1]
    omega

end Collatz.RestartStudy
