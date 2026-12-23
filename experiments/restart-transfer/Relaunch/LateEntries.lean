import Relaunch.LossThreshold
import Relaunch.PhaseCode

/-!
The growing list of smaller partners in LongerAges and the common integer
shift attached to a defect vector in ParityComparison.
-/
namespace Collatz.RestartStudy.LateEntries
open ShortReversal RankFloor FirstLoss PhaseCode

def Tested (x j t : Nat) : Prop :=
  Above x t ∧ ∀ y, 0 < y → y < x → y ≤ 2^(j/2) →
    ∀ i l, i ≤ t → l ≤ t → run i x ≠ run l y

theorem monotone {x j k t u : Nat} (ok : Tested x k u)
    (hj : j ≤ k) (ht : t ≤ u) : Tested x j t := by
  refine ⟨fun i h => ok.1 i (by omega), ?_⟩
  intro y pos small bound i l hi hl
  exact ok.2 y pos small
    (Nat.le_trans bound (Nat.pow_le_pow_right (by decide) (by omega)))
    i l (by omega) (by omega)

theorem all_clocks {x : Nat} {t : Nat → Nat} (pos : 0 < x)
    (grows : ∀ j, j ≤ t j) :
    (∀ j, Tested x j (t j)) ↔ ∀ n, Clear x n := by
  constructor
  · intro ok n y py less i l hi hl
    let j := n + 2*y
    have gj : y ≤ 2^(j/2) := by
      have lt : y < 2^y := Nat.lt_two_pow_self
      exact Nat.le_trans (Nat.le_of_lt lt)
        (Nat.pow_le_pow_right (by decide) (by unfold j; omega))
    have hn : n ≤ t j := Nat.le_trans (by unfold j; omega) (grows j)
    exact (ok j).2 y py less gj i l (by omega) (by omega)
  intro clear j
  exact ⟨clear_above pos (clear (t j)),
    fun y py less _ => clear (t j) y py less⟩

theorem convergence_iff {t : Nat → Nat → Nat} (grows : ∀ x j, j ≤ t x j) :
    (∀ x, 0 < x → HitsOne x) ↔ ¬∃ x, 1 < x ∧ ∀ j, Tested x j (t x j) := by
  rw [all_iff]
  apply not_congr
  constructor
  · rintro ⟨x,hx,ok⟩
    exact ⟨x,hx,(all_clocks (by omega) (grows x)).mpr ok⟩
  rintro ⟨x,hx,ok⟩
  exact ⟨x,hx,(all_clocks (by omega) (grows x)).mp ok⟩

private theorem mul_step (y : Nat) : 2*(T y + 1) ≤ 3*(y+1) := by
  unfold T
  split <;> omega

theorem scaled (i y : Nat) : 2^i*(run i y+1) ≤ 3^i*(y+1) := by
  induction i generalizing y with
  | zero => simp [run]
  | succ i ih =>
    rw [run,Nat.pow_succ,Nat.pow_succ]
    have h := Nat.mul_le_mul_left (3^i) (mul_step y)
    have g := Nat.mul_le_mul_left 2 (ih (T y))
    grind

private theorem longer {x z i t : Nat} (hi : i ≤ t)
    (h : 3^t*z ≤ 2^t*x) : 3^i*z ≤ 2^i*x := by
  induction t with
  | zero => rw [show i=0 by omega]; exact h
  | succ t ih =>
    by_cases e : i = t+1
    · rw [e]; exact h
    rw [Nat.pow_succ,Nat.pow_succ] at h
    apply ih (by omega)
    grind

/-- At all these sizes a small partner cannot reach the height of the start. -/
theorem out_of_range {x y i t j : Nat} (hi : i ≤ t) (hy : y ≤ 2^(j/2))
    (gap : 3^t*(2^(j/2)+1) ≤ 2^t*x) : run i y < x := by
  have h := longer hi gap
  have g := Nat.mul_le_mul_left (3^i) (Nat.add_le_add_right hy 1)
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans (scaled i y) (Nat.le_trans g h))
    (Nat.pow_pos (by decide))

theorem height_only {x j t : Nat} (gap : 3^t*(2^(j/2)+1) ≤ 2^t*x) :
    Tested x j t ↔ Above x t := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro y _ _ hy i l hi hl
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (out_of_range hl hy gap) (h i hi))

/-- One term for each defect. The integers q i are the successive powers
of two in the defect equations. -/
def offset (k : Nat → Nat) (q d : Nat → Int) : Nat → Int
  | 0 => 0
  | s+1 => offset k q d s + 3^(k s)*(q s*d s)

theorem expand {s : Nat} {k : Nat → Nat} {q a d : Nat → Int}
    (code : Code s k q a d) :
    3^(k 0)*a 0 + offset k q d s = 3^(k s)*a s := by
  induction s with
  | zero => simp [offset]
  | succ s ih =>
    have init := ih (fun i h => code i (by omega))
    obtain ⟨le,eq⟩ := code s (by omega)
    have e : (3:Int)^(k (s+1)) = 3^(k s)*3^(k (s+1)-k s) := by
      rw [← Int.pow_add,Nat.add_sub_of_le le]
    rw [offset,← Int.add_assoc,init,e,Int.mul_assoc,← Int.mul_add,← eq]
    grind

/-- This is the congruence after clearing the odd multiplier. The shift
requires only the defects and relative odd counts, through the offset. -/
theorem shifted {s : Nat} {k : Nat → Nat} {q a d : Nat → Int}
    {M u v shift : Int} (code : Code s k q a d)
    (source : Residue (k 0) v (u*a 0) M)
    (adjust : ∃ t : Int, 3^(k s)*shift + offset k q d s = M*t) :
    Residue (k s) v (u*(a s+shift)) M := by
  obtain ⟨t,ht⟩ := source
  obtain ⟨r,hr⟩ := adjust
  have e := expand code
  refine ⟨t+u*r,?_⟩
  have lift := congrArg (fun z => u*z) e
  have aux := congrArg (fun z => u*z) hr
  grind

end Collatz.RestartStudy.LateEntries
