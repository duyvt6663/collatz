import Relaunch.Hidden
import Relaunch.BackJump
import Relaunch.Overlap
import Relaunch.LargeJumps

/-! All the restarts inside a long window can jump on every available
    edge, while the first reading moves by less than any fixed threshold. -/
namespace Collatz.RestartStudy

/-- The lift of BABA... stays in one of ten residue classes. -/
def Phase (x : Node) (s : Bool) (c : ℕ) :=
  1 ≤ c ∧ c ≤ 10 ∧ 11*x.base = c*x.scale + (if s then 9 else 8)

theorem Edge.flip_phase {x y : Node} {s : Bool} {c h : ℕ}
    (e : Edge x y s h) (g : Good x) (a : Phase x s c) (l : 31 ≤ x.scale ∨ x=root) :
    (∃ f, Phase y (!s) f) ∧ ¬Gentle x y s := by
  rcases l with l|rfl
  case inr =>
    have v : c*27+(if s then 9 else 8)=143 := by exact a.2.2.symm
    have o : s=false := by cases s <;> simp at v ⊢; omega
    subst s
    simp only [Edge,width,val,root,Bool.false_eq_true,if_false] at e
    have dh : h=1 := by omega
    refine ⟨⟨2,?_⟩,?_⟩ <;>
      simp only [Phase,Gentle,root,Bool.not_false,if_true,Bool.false_eq_true,if_false] <;> omega
  have odd := Nat.coprime_two_right.mpr (show Odd x.scale from
    ⟨x.scale/2,by have := g.2.2;omega⟩)
  have cp : Nat.Coprime (width s) x.scale := by
    cases s
    · exact odd.symm.pow_left 3
    · exact odd.symm
  obtain ⟨pos,small,eq⟩ := a
  have hd : h < width s := e.1
  have dvd : width s ∣ c+11*h := by
    apply cp.dvd_of_dvd_mul_left
    cases s <;> simp only [Edge,val,width,if_true,Bool.false_eq_true,if_false] at e eq ⊢
    · refine ⟨11*(val x h/8)-1,?_⟩
      unfold val
      rw [Nat.mul_comm x.scale,Nat.add_mul,Nat.mul_assoc 11,mul_comm h]
      omega
    · refine ⟨(11*(x.base+x.scale*h)-9)/2,?_⟩
      rw [Nat.mul_comm x.scale,Nat.add_mul,Nat.mul_assoc 11,mul_comm h]
      omega
  obtain ⟨f,hf⟩ := dvd
  have b := congrArg (fun z => z*x.scale) hf
  rw [Nat.add_mul,Nat.mul_assoc 11,mul_comm h,Nat.mul_assoc] at b
  have new : Phase y (!s) f := by
    cases s <;>
      simp only [Edge,val,width,if_true,Bool.false_eq_true,if_false,Phase,
        Bool.not_true,Bool.not_false] at e eq hf hd b ⊢ <;>
      rw [e.2.1,Nat.mul_left_comm f] <;> omega
  refine ⟨⟨f,new⟩,?_⟩
  have apart : c*x.scale+x.scale ≤ f*x.scale ∨ f*x.scale+x.scale ≤ c*x.scale := by
    have ne : f≠c := by
      cases s <;> simp only [width,if_true,Bool.false_eq_true,if_false] at hd hf <;> omega
    rcases lt_or_gt_of_ne ne with u|u
    · exact Or.inr (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right x.scale u)
    · exact Or.inl (by simpa [Nat.succ_mul] using Nat.mul_le_mul_right x.scale u)
  obtain ⟨_,_,ny⟩ := new
  cases s <;>
    simp only [Edge,if_true,Bool.false_eq_true,if_false,Gentle,Bool.not_false,
      Bool.not_true] at e eq ny ⊢ <;>
    rw [e.2.1,Nat.mul_left_comm f] at ny <;> omega

def Alternates (q : Path) := ∀ i, q.kind i=decide (i%2=1)

theorem Alternates.loud {q : Path} (a : Alternates q) (j : ℕ) :
    ¬Gentle (q.node j) (q.node (j+1)) (q.kind j) := by
  have step (i c : ℕ) (h : Phase (q.node i) (q.kind i) c) :=
    (q.move i).flip_phase (q.good i) h (by
      cases i with
      | zero => exact .inr q.start
      | succ i =>
        have := (q.scale_bound (i+1)).1
        rw [pow_succ] at this
        have : 0<(3:ℕ)^i := by positivity
        exact .inl (by omega))
  have phase (i : ℕ) : ∃ c, Phase (q.node i) (q.kind i) c := by
    induction i with
    | zero => rw [a 0,q.start]; exact ⟨5,by unfold Phase root;decide⟩
    | succ i ih =>
      obtain ⟨c,h⟩ := ih
      rw [show q.kind (i+1)=(!q.kind i) by rw [a,a];apply Bool.eq_iff_iff.mpr;simp;omega]
      exact (step i c h).1
  obtain ⟨c,h⟩ := phase j
  exact (step j c h).2

theorem Alternates.repeat {q : Path} (a : Alternates q) (i : ℕ) : Restart q q (2*i) := by
  refine ⟨?_,?_⟩
  · intro j
    rw [a,a,show (2*i+j)%2=j%2 by omega]
  · cases i with
    | zero => exact .inl rfl
    | succ i =>
      refine .inr ⟨2*i,by omega,?_,?_⟩ <;> rw [a] <;> simp

theorem Alternates.qualifies {q : Path} (a : Alternates q) : ¬Maximal q := by
  rintro ⟨N,h⟩
  let d := 2*(12*N+15)
  have z : Locked q true N (5*(d+N)+6) := fun i l _ => h i l
  exact no_overlap z z (a.repeat (12*N+15)).1 (by omega) (by unfold d;omega)

/-- A maximal tail on the first reading fills the carry completely. -/
theorem Link.maximal {p q : Path} {d m : ℕ} {c : ℕ → ℕ} (h : Link p q d m c)
    (z : Maximal p) : Maximal q := by
  obtain ⟨N,z⟩ := z
  have step (i : ℕ) (l : N ≤ i) :
      (c i+1=m → q.digit i+1=width (q.kind i)) ∧
      (c i+1=m ∨ c i<c (i+1)) ∧ c i≤c (i+1) := by
    have a := z (d+i) (by omega)
    rw [h.follows] at a
    have b := h.balance i
    have t : q.digit i < width (q.kind i) := (q.move i).1
    have := h.lt i
    have := h.lt (i+1)
    cases o : q.kind i <;>
      simp only [width,o,Bool.false_eq_true,if_true,if_false] at a b t ⊢
    · rw [show p.digit (d+i)=7 by omega] at b
      omega
    · rw [show p.digit (d+i)=1 by omega] at b
      omega
  have inc (i : ℕ) (l : N ≤ i) : c i+1=m ∨ i≤c i+N := by
    induction i,l using Nat.le_induction with
    | base => omega
    | succ i le ih =>
      have := (step i le).2
      have := h.lt (i+1)
      omega
  refine ⟨N+m,fun i l => (step i (by omega)).1 ?_⟩
  have := inc i (by omega)
  have := h.lt i
  omega

/-- At every even offset in the suffix there is a restart jumping on
    every subsequent edge. Any finite initial portion of all these
    jumps can be invisible at the chosen precision on the first reading. -/
theorem alternating_hidden (b L : ℕ) (l : 1≤b) :
    ∃ p q d, NextLaunch p q d ∧ ¬Maximal p ∧ ¬Maximal q ∧ Alternates q ∧
      (∀ i, Restart p q (d+2*i)) ∧
      (∀ j, ¬Gentle (q.node j) (q.node (j+1)) (q.kind j)) ∧
      (∀ j<L, BelowJump p (2^b) (d+j) ∧ p.digit (d+j)=0) := by
  obtain ⟨q,f⟩ := every_branch (fun i => decide (i%2=1))
  have a : Alternates q := fun i => congrFun f i
  obtain ⟨p,d,next,small,low⟩ := q.mask b L l
  obtain ⟨m,c,h⟩ := next.1.link
  refine ⟨p,q,d,next,fun z => a.qualifies (h.maximal z),a.qualifies,a,
    fun i => next.1.trans (a.repeat i),a.loud,?_⟩
  intro j v
  refine ⟨below_of_small (small j v.le) ?_,low j v⟩
  rw [Nat.add_assoc]
  exact small _ v

end Collatz.RestartStudy
