import Relaunch.TransferLink

/-! Exact composition of restart links along one itinerary. -/
namespace Collatz.RestartStudy

private theorem node_exp (p : Path) (d : ℕ) :
    ∃ E, d ≤ E ∧ E ≤ 2*d ∧ (p.node d).scale=3^E*27 := by
  induction d with
  | zero => exact ⟨0,by decide,by decide,by rw [p.start];decide⟩
  | succ d ih =>
    obtain ⟨E,h,k,e⟩ := ih
    have t := p.move d
    cases z : p.kind d <;> simp only [Edge,z,Bool.false_eq_true,if_true,if_false] at t
    · exact ⟨E+2,by omega,by omega,by rw [t.2.1,e,pow_add];ring⟩
    · exact ⟨E+1,by omega,by omega,by rw [t.2.1,e,pow_succ];ring⟩

theorem Link.exponent {p q : Path} {d m : ℕ} {c : ℕ → ℕ} (h : Link p q d m c) :
    ∃ E, d ≤ E ∧ E ≤ 2*d ∧ m=3^E := by
  obtain ⟨E,l,u,b⟩ := node_exp p d
  have s := h.scale 0
  rw [Nat.add_zero,b,q.start] at s
  exact ⟨E,l,u,Nat.eq_of_mul_eq_mul_right (by decide : 0<27) s.symm⟩

theorem Link.bounds {p q : Path} {d m : ℕ} {c : ℕ → ℕ} (h : Link p q d m c) :
    3^d ≤ m ∧ m ≤ 9^d ∧ Nat.Coprime m 2 := by
  obtain ⟨E,l,u,rfl⟩ := h.exponent
  refine ⟨Nat.pow_le_pow_right (by decide) l,?_,(show Nat.Coprime 3 2 by decide).pow_left E⟩
  have b := Nat.pow_le_pow_right (by decide : (0:ℕ)<3) u
  rw [pow_mul] at b
  exact b

theorem Link.unique {p q : Path} {d m n : ℕ} {c k : ℕ → ℕ}
    (h : Link p q d m c) (g : Link p q d n k) : m=n ∧ c=k := by
  have pos (i : ℕ) : 0 < (q.node i).scale := by have := (q.good i).2.1; omega
  refine ⟨Nat.eq_of_mul_eq_mul_right (pos 0) ((h.scale 0).symm.trans (g.scale 0)),?_⟩
  funext i
  exact Nat.eq_of_mul_eq_mul_left (pos i)
    (Nat.add_left_cancel ((h.base i).symm.trans (g.base i)))

theorem Link.follows {p q : Path} {d m : ℕ} {c : ℕ → ℕ} (h : Link p q d m c) :
    Follows p q d := by
  intro j
  have a := p.move (d+j)
  have b := q.move j
  have z : 0 < m*(q.node j).scale :=
    Nat.mul_pos h.pos (by have := (q.good j).2.1;omega)
  have s := h.scale (j+1)
  rw [←Nat.add_assoc] at s
  cases i : p.kind (d+j) <;> cases k : q.kind j
  · rfl
  · simp only [Edge,i,k,Bool.false_eq_true,if_true,if_false] at a b
    rw [a.2.1,b.2.1,h.scale j,Nat.mul_left_comm m 3] at s
    omega
  · simp only [Edge,i,k,Bool.false_eq_true,if_true,if_false] at a b
    rw [a.2.1,b.2.1,h.scale j,Nat.mul_left_comm m 9] at s
    omega
  · rfl

/-- A third restart sees the new carry as the lower-order part,
    with the intervening scale multiplying the previous carry. -/
theorem Link.compose {p q z : Path} {d e m n : ℕ} {c k : ℕ → ℕ}
    (h : Link p q d m c) (g : Link q z e n k) :
    Link p z (d+e) (m*n) (fun i => n*c (e+i)+k i) := by
  refine ⟨Nat.mul_pos h.pos g.pos,?_,?_,?_,?_⟩
  · intro i
    have l := Nat.mul_le_mul_left n (show c (e+i)+1 ≤ m from h.lt (e+i))
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm n m] at l
    have u := g.lt i
    omega
  · intro i
    rw [Nat.add_assoc d e i,h.scale,g.scale,Nat.mul_assoc]
  · intro i
    rw [Nat.add_assoc d e i,h.base,g.base,g.scale]
    ring
  · intro i
    have a := h.balance (e+i)
    rw [g.follows i,←Nat.add_assoc d e i] at a
    rw [←Nat.add_assoc e i 1]
    calc
      _ = n*(width (z.kind i)*c (e+i+1))+(width (z.kind i)*k (i+1)+z.digit i) := by ring
      _ = k i+n*(width (z.kind i)*c (e+i+1)+q.digit (e+i)) := by rw [g.balance];ring
      _ = _ := by rw [a];ring

end Collatz.RestartStudy
