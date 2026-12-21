import Relaunch.Beyond

/-! Match two variable-length words by paying one for A and q+1 for B. -/
namespace Collatz.RestartStudy.Weighted

/-- Number of possible words stopped when total cost first reaches n. -/
def cuts (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => cuts q n + cuts q (n-q)

def tail (r : ℕ → Bool) (i : ℕ) := r (i+1)

def code (q : ℕ) : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, r => if r 0 then code q n (tail r) else cuts q n + code q (n-q) (tail r)

def weight (q : ℕ) (a : Bool) : ℕ := if a then 1 else q+1

def costOf (q : ℕ) (r : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => weight q (r 0) + costOf q (tail r) k

/-- The first k rows agree. They cost at least n and overshoot by at most q. -/
def Match (q n : ℕ) (r s : ℕ → Bool) : Prop :=
  ∃ k≤n, (∀ i<k, r i=s i) ∧ n≤costOf q r k ∧ costOf q r k≤n+q

theorem code_lt (q n : ℕ) (r : ℕ → Bool) : code q n r < cuts q n := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    cases n with
    | zero => simp [cuts,code]
    | succ n =>
      have a := ih n (by omega) (tail r)
      have b := ih (n-q) (by omega) (tail r)
      rw [code,cuts]
      split <;> omega

theorem split_code {q n : ℕ} {r s : ℕ → Bool}
    (h : code q (n+1) r=code q (n+1) s) :
    r 0=s 0 ∧ code q (n+1-weight q (r 0)) (tail r)=
      code q (n+1-weight q (r 0)) (tail s) := by
  have a := code_lt q n (tail r)
  have b := code_lt q n (tail s)
  cases u : r 0 <;> cases v : s 0 <;>
    simp only [code,weight,u,v,Bool.false_eq_true,if_false,if_true,
      Nat.add_sub_add_right,Nat.add_sub_cancel] at h ⊢ <;> simp_all
  omega

theorem match_of_code {q n : ℕ} {r s : ℕ → Bool}
    (h : code q n r=code q n s) : Match q n r s := by
  induction n using Nat.strong_induction_on generalizing r s with
  | h n ih =>
    cases n with
    | zero => exact ⟨0,le_rfl,by intros;omega,by simp [costOf],by simp [costOf]⟩
    | succ n =>
      obtain ⟨head,e⟩ := split_code h
      have b : 1≤weight q (r 0) ∧ weight q (r 0)≤q+1 := by
        unfold weight;split <;> omega
      obtain ⟨k,le,same,lo,hi⟩ := ih _ (by omega : n+1-weight q (r 0)<n+1) e
      have bound : costOf q (tail r) k≤n+1+q-weight q (r 0) := by
        by_cases a : n+1≤weight q (r 0)
        · rw [show k=0 by omega,costOf];omega
        omega
      refine ⟨k+1,by omega,?_,by rw [costOf];omega,by rw [costOf];omega⟩
      rintro (_|i) lt
      · exact head
      · exact same i (by omega)

end Collatz.RestartStudy.Weighted
