import Relaunch.Basic

/-! Rigidity of the symbolic tree with widths one bit for A and three for B.
    No surjectivity, continuity, arithmetic or survivor assumption is required. -/
namespace Collatz.RestartStudy.Rigidity

abbrev Address := ℕ → Bool

def bits (a : Bool) : ℕ := if a then 1 else 3
def tail (p : Address) : Address := fun i => p (i+1)
def push (a : Bool) (p : Address) : Address
  | 0 => a
  | i+1 => p i

def weight : List Bool → ℕ
  | [] => 0
  | a :: u => bits a + weight u

def prepend : List Bool → Address → Address
  | [], p => p
  | a :: u, p => push a (prepend u p)

/-- First differing row, with the common prefix measured in bits. -/
inductive Apart : Address → Address → ℕ → Prop
  | here {p q : Address} (e : p 0 ≠ q 0) : Apart p q 0
  | step {p q : Address} {n : ℕ} (e : p 0 = q 0)
      (d : Apart (tail p) (tail q) n) : Apart p q (bits (p 0) + n)

/-- A single shift in all first-disagreement depths. -/
def Scales (g : Address → Address) (k : ℕ) : Prop :=
  ∀ ⦃p q n⦄, Apart p q n → Apart (g p) (g q) (k+n)

private theorem bits_pos (a : Bool) : 0<bits a := by cases a <;> decide

private theorem Apart.zero {p q n} (a : Apart p q n) (z : n=0) : p 0 ≠ q 0 := by
  cases a with
  | here h => exact h
  | step h _ => have := bits_pos (p 0);omega

private theorem Apart.pos {p q n} (a : Apart p q n) (z : 0<n) : p 0 = q 0 := by
  cases a with
  | here _ => omega
  | step h _ => exact h

private theorem Apart.drop {p q n} (a : Apart p q n) (h : p 0 = q 0) :
    bits (p 0) ≤ n ∧ Apart (tail p) (tail q) (n-bits (p 0)) := by
  cases a with
  | here u => exact False.elim (u h)
  | step _ d => exact ⟨by omega,by simpa using d⟩

private theorem Apart.push_both {p q n} (d : Apart p q n) (a : Bool) :
    Apart (push a p) (push a q) (bits a+n) :=
  Apart.step rfl d

/-- A unit isometry cannot interchange A and B. Two A-addresses can
    separate at bit one, but two B-addresses agree through bit three. -/
theorem Scales.unit_head {g : Address → Address} (h : Scales g 0) (p : Address) :
    g p 0 = p 0 := by
  let x : Address := fun _ => true
  let y : Address := push true (fun _ => false)
  let z : Address := fun _ => false
  have a : Apart x y 1 := Apart.step (p:=x) (q:=y) (n:=0) rfl (Apart.here (by decide))
  have b : g x 0 = true := by
    have t := h a
    have m := (t.drop (t.pos (by decide))).1
    cases e : g x 0
    · rw [e] at m;exact False.elim (by revert m;decide)
    · rfl
  have c : g z 0 = false := by
    have u := (h (Apart.here (p:=x) (q:=z) (by decide))).zero rfl
    rw [b] at u
    cases e : g z 0 <;> simp_all
  cases e : p 0
  · have u := (h (Apart.here (p:=x) (q:=p) (by rw [e];decide))).zero rfl
    rw [b] at u
    cases v : g p 0 <;> simp_all
  · have u := (h (Apart.here (p:=z) (q:=p) (by rw [e];decide))).zero rfl
    rw [c] at u
    cases v : g p 0 <;> simp_all

private theorem Scales.unit_tail {g : Address → Address} (h : Scales g 0) (a : Bool) :
    Scales (fun p => tail (g (push a p))) 0 := by
  intro p q n d
  have v : g (push a p) 0 = a := h.unit_head _
  have b := h (d.push_both a)
  have e := (b.drop (v.trans (h.unit_head (push a q)).symm)).2
  rw [v,Nat.zero_add,Nat.add_sub_cancel_left] at e
  simpa only [Nat.zero_add] using e

/-- A distance-preserving map into the tree fixes every address. -/
theorem Scales.unit_id {g : Address → Address} (h : Scales g 0) (p : Address) :
    g p = p := by
  have aux (n : ℕ) (g : Address → Address) (h : Scales g 0) (p : Address) :
      g p n = p n := by
    induction n generalizing g p with
    | zero => exact h.unit_head p
    | succ n ih =>
      have e : push (p 0) (tail p) = p := by funext i;cases i <;> rfl
      have r := ih _ (h.unit_tail (p 0)) (tail p)
      simp only [e] at r
      exact r
  exact funext (fun n => aux n g h p)

private theorem Scales.strip {g : Address → Address} {k : ℕ} (h : Scales g k)
    (pos : 0<k) :
    ∃ a, bits a ≤ k ∧ (∀ p, g p 0 = a) ∧ Scales (fun p => tail (g p)) (k-bits a) := by
  let x : Address := fun _ => true
  let y : Address := fun _ => false
  have same {p q : Address} (a : p 0 ≠ q 0) : g p 0=g q 0 :=
    (h (Apart.here a)).pos (by omega)
  have e : g x 0=g y 0 := same (by decide)
  have all (p : Address) : g p 0=g x 0 := by
    cases v : p 0
    · exact same (by rw [v];decide)
    · exact (same (q:=y) (by rw [v];decide)).trans e.symm
  have low := ((h (Apart.here (p:=x) (q:=y) (by decide))).drop e).1
  refine ⟨g x 0,by omega,all,?_⟩
  intro p q n d
  have t := ((h d).drop ((all p).trans (all q).symm)).2
  rw [all p,show k+n-bits (g x 0)=k-bits (g x 0)+n by omega] at t
  exact t

/-- Every uniform scaling simply prepends one fixed finite word.
    In particular k is attained as the exact width of a prefix. -/
theorem Scales.prefix {g : Address → Address} {k : ℕ} (h : Scales g k) :
    ∃ v, weight v=k ∧ ∀ p, g p = prepend v p := by
  induction k using Nat.strong_induction_on generalizing g with
  | h k ih =>
    by_cases z : k=0
    · subst k
      exact ⟨[],rfl,fun p => h.unit_id p⟩
    obtain ⟨a,le,all,next⟩ := h.strip (by omega)
    have := bits_pos a
    obtain ⟨v,w,t⟩ := ih _ (by omega : k-bits a<k) next
    refine ⟨a::v,by rw [weight,w];omega,?_⟩
    intro p
    funext i
    cases i with
    | zero => exact all p
    | succ j => exact congrFun (t p) j

end Collatz.RestartStudy.Rigidity
