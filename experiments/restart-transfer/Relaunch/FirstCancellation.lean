import Relaunch.VisitCharge

/-!
Exact cancellation of the changes of two histograms under the shortcut map.
Compare MeetingLaw equations (1), (4) and the finite identity behind (7).
-/
namespace Collatz.RestartStudy.FirstCancellation
open ShortReversal RankFloor

abbrev Mass := Nat → Nat

def push (f : Mass) (y : Nat) : Nat :=
  f (2*y) + if y%3=2 then f ((2*y-1)/3) else 0

theorem parents (x y : Nat) : T x = y ↔
    x = 2*y ∨ (y%3=2 ∧ x=(2*y-1)/3) := by
  unfold T
  split <;> omega

def atom (x cost y : Nat) := if x=y then cost else 0

theorem push_atom (x cost : Nat) :
    push (atom x cost) = atom (T x) cost := by
  funext y
  unfold push atom
  by_cases eq : T x = y
  · rw [if_pos eq]
    rcases (parents x y).mp eq with ev | ⟨c,od⟩
    · rw [if_pos ev]
      split
      · rw [if_neg (by omega : x ≠ (2*y-1)/3),Nat.add_zero]
      · rfl
    · rw [if_neg (by omega : x ≠ 2*y),if_pos c,if_pos od,Nat.zero_add]
  rw [if_neg eq]
  have h := mt (parents x y).mpr eq
  rw [if_neg (by omega : x ≠ 2*y)]
  split
  · rw [if_neg (by omega : x ≠ (2*y-1)/3)]
  · rfl

theorem push_add (f g : Mass) :
    push (fun y => f y + g y) = fun y => push f y + push g y := by
  funext y
  simp only [push]
  split <;> omega

/-- Weights may be scaled to integers with one common denominator. -/
def histogram (l : List Nat) (w : Mass) (n : Nat) : Mass :=
  fun y => VisitCharge.sum l (fun x => atom (run n x) (w x) y)

theorem hist_cons (l : List Nat) (w : Mass) (n x : Nat) :
    histogram (x::l) w n = fun y => atom (run n x) (w x) y + histogram l w n y := rfl

theorem evolve (l : List Nat) (w : Mass) (n : Nat) :
    push (histogram l w n) = histogram l w (n+1) := by
  induction l with
  | nil =>
    funext y
    simp [push,histogram]
  | cons x l ih =>
    rw [hist_cons,hist_cons,push_add,push_atom,ih]
    have h : run (n+1) x = T (run n x) := run_add n 1 x
    rw [h]

def plus (old now : Mass) : Mass := fun x => now x - old x

def loss (old now : Mass) (u : Nat) : Nat :=
  min (push (plus old now) u) (push (plus now old) u)

/-- Cancel only the fresh amounts. -/
theorem divide (old now : Mass) :
    push (plus old now) =
      fun u => loss old now u + plus (push old) (push now) u := by
  funext u
  simp only [loss,push,plus]
  split <;> omega

theorem opposite {old now : Mass} {u : Nat} (pos : 0 < loss old now u) :
    u%3 = 2 ∧
      let v := (2*u-1)/3
      (old v < now v ∧ now (2*u) < old (2*u)) ∨
      (now v < old v ∧ old (2*u) < now (2*u)) := by
  unfold loss push plus at pos
  dsimp
  split at pos <;> omega

theorem outside {old now : Mass} {u : Nat} (pair : u%3=2)
    (cyclic : old ((2*u-1)/3) ≤ now ((2*u-1)/3))
    (output : push old u ≤ push now u) :
    loss old now u = old (2*u) - now (2*u) := by
  simp only [loss,push,plus,pair,if_true] at *
  omega

theorem at_two {old now : Mass} (one : old 1 ≤ now 1)
    (two : push old 2 ≤ push now 2) :
    loss old now 2 = old 4 - now 4 :=
  outside (by decide) one two

theorem at_four {l : List Nat} {w : Mass} {n : Nat}
    (one : histogram l w n 1 ≤ histogram l w (n+1) 1)
    (two : histogram l w (n+1) 2 ≤ histogram l w (n+2) 2) :
    loss (histogram l w n) (histogram l w (n+1)) 2 =
      histogram l w n 4 - histogram l w (n+1) 4 := by
  apply at_two one
  rw [evolve,evolve]
  exact two

def forward : Nat → Mass → Mass
  | 0, f => f
  | j+1, f => push (forward j f)

/-- Carry previously canceled pairs along and then record the fresh ones. -/
def met (old now : Mass) : Nat → Mass
  | 0 => fun _ => 0
  | j+1 => fun u =>
      push (met old now j) u + loss (forward j old) (forward j now) u

theorem accumulated (old now : Mass) (j : Nat) :
    forward j (plus old now) =
      fun u => met old now j u + plus (forward j old) (forward j now) u := by
  induction j with
  | zero => funext u; simp [met,forward]
  | succ j ih =>
    rw [forward,ih,push_add,divide]
    funext u
    simp only [met,forward,Nat.add_assoc]

theorem symmetric (old now : Mass) (j : Nat) : met old now j = met now old j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext u
    simp only [met,ih,loss,Nat.min_comm]

theorem largest (old now : Mass) (j u : Nat) :
    min (forward j (plus old now) u) (forward j (plus now old) u) =
      met old now j u := by
  rw [accumulated,accumulated,←symmetric old now]
  simp only [plus]
  omega

theorem carried (l : List Nat) (w : Mass) (n j : Nat) :
    forward j (histogram l w n) = histogram l w (n+j) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [forward,ih,evolve,Nat.add_assoc]

/-- The matched total on actual endpoint rows equals the sum carried from
all previous first matches. -/
theorem all_dates (l : List Nat) (w : Mass) (n j : Nat) :
    let f := histogram l w n
    let g := histogram l w (n+1)
    forward j (plus f g) = fun u =>
      met f g j u + plus (histogram l w (n+j)) (histogram l w (n+j+1)) u := by
  dsimp only
  rw [accumulated,carried,carried,show n+1+j = n+j+1 by omega]

end Collatz.RestartStudy.FirstCancellation
