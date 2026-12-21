import Relaunch.FirstLoss

/-!
Finite loss filters. Scale rational masses to integers on a finite interval.
List entries are departures, carrying their selection index, weight and the
threshold used on that date. No distinctness of selection indices is required.
-/
namespace Collatz.RestartStudy.LossThreshold

structure Charge where
  index : Nat
  weight : Nat
  gate : Nat

def total (f : Charge → Bool) : List Charge → Nat
  | [] => 0
  | a::xs => (if f a then a.weight else 0) + total f xs

def later (r : Nat) (x : Charge) : Bool := decide (r ≤ x.index)

def keep (Q : Nat → Nat) (x : Charge) : Bool := decide (x.gate < Q x.index)

private theorem cover (xs : List Charge) (f : Charge → Bool) (r : Nat)
    (old : ∀ x, x ∈ xs → x.index < r → f x = true) :
    total (fun _ => true) xs ≤ total f xs + total (later r) xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have h := ih (fun x hx => old x (by simp [hx]))
    by_cases ha : a.index < r
    · have yes := old a (by simp) ha
      simp only [total, yes, if_true]
      omega
    · have high : later r a = true := by simp [later]; omega
      simp only [total, high, if_true]
      omega

/-- A last crossing needs only a bound on all later selections put together.
The remainder is the mass still present at the end of the interval. -/
theorem last_crossing {xs : List Charge} {f : Charge → Bool} {A T r rest : Nat}
    (budget : A ≤ rest + total (fun _ => true) xs)
    (tail : total (later r) xs ≤ T)
    (old : ∀ x, x ∈ xs → x.index < r → f x = true) :
    A ≤ rest + total f xs + T := by
  have := cover xs f r old
  omega

private theorem first_small {Q : Nat → Nat} {T i : Nat} (w : Q i ≤ T) :
    ∃ r, Q r ≤ T ∧ ∀ j, j < r → T < Q j := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ Q j ≤ T
    · obtain ⟨j,hj,low⟩ := h
      exact ih j hj low
    · exact ⟨i,w,fun j hj => Nat.lt_of_not_ge (fun le => h ⟨j,hj,le⟩)⟩

/-- Even with a changing gate, all omitted charges over this whole interval
fit the one budget T. The hypothesis on Q concerns unfiltered charges. -/
theorem at_peak {xs : List Charge} {Q : Nat → Nat} {A T rest : Nat}
    (budget : A ≤ rest + total (fun _ => true) xs)
    (tails : ∀ i, total (later i) xs ≤ Q i)
    (peak : ∀ x, x ∈ xs → x.gate ≤ T) :
    A ≤ rest + total (keep Q) xs + T := by
  by_cases h : ∃ i, Q i ≤ T
  · obtain ⟨i,hi⟩ := h
    obtain ⟨r,hr,early⟩ := first_small hi
    apply last_crossing budget (Nat.le_trans (tails r) hr)
    intro x hx low
    exact decide_eq_true (Nat.lt_of_le_of_lt (peak x hx) (early _ low))
  · have all : total (fun _ => true) xs = total (keep Q) xs := by
      clear tails budget
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        have no : T < Q x.index := Nat.lt_of_not_ge (fun le => h ⟨x.index,le⟩)
        have yes : keep Q x = true :=
          decide_eq_true (Nat.lt_of_le_of_lt (peak x (by simp)) no)
        rw [total,total,yes,ih (fun a ha => peak a (by simp [ha]))]
    omega

end Collatz.RestartStudy.LossThreshold
