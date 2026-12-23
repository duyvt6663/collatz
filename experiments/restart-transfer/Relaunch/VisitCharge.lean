import Relaunch.VisitTransfer

/-!
A finite sum over launches with possibly many launches using the same receiver.
All weights can be rescaled to natural numbers using common denominators.
-/
namespace Collatz.RestartStudy.VisitCharge
open VisitTransfer

def sum (l : List Nat) (f : Nat → Nat) := (l.map f).sum

@[simp] theorem nil (f : Nat → Nat) : sum [] f = 0 := rfl
@[simp] theorem cons (x : Nat) (l : List Nat) (f : Nat → Nat) :
    sum (x::l) f = f x + sum l f := rfl

theorem add (l : List Nat) (f g : Nat → Nat) :
    sum l (fun v => f v + g v) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [cons,cons,cons,ih]; omega

theorem scale (l : List Nat) (k : Nat) (f : Nat → Nat) :
    sum l (fun v => k*f v) = k*sum l f := by
  induction l with
  | nil => simp
  | cons x l ih => rw [cons,cons,ih,Nat.mul_add]

theorem le (l : List Nat) {f g : Nat → Nat} (h : ∀ v ∈ l, f v ≤ g v) :
    sum l f ≤ sum l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h x (by simp)) (ih (fun v hv => h v (by simp [hv])))

theorem one (l : List Nat) {v : Nat} (hv : v ∈ l) (f : Nat → Nat) :
    f v ≤ sum l f := by
  induction l with
  | nil => simp at hv
  | cons x l ih =>
    rw [cons]
    rcases List.mem_cons.mp hv with eq | mem
    · rw [eq]; omega
    have g := ih mem
    omega

theorem swap (l r : List Nat) (f : Nat → Nat → Nat) :
    sum l (fun v => sum r (f v)) = sum r (fun w => sum l (fun v => f v w)) := by
  induction l with
  | nil =>
    rw [nil]
    simp only [nil]
    induction r with
    | nil => rfl
    | cons _ _ ih => rw [cons,Nat.zero_add,←ih]
  | cons x l ih =>
    rw [cons,ih]
    simp only [cons,add]

/-- Each column is the incoming weight before multiplying by the value there. -/
def column (l : List Nat) (weight send : Nat → Nat) (w : Nat) :=
  sum l (fun v => if send v = w then weight v else 0)

theorem charge (l r : List Nat) (weight send value : Nat → Nat) (A B : Nat)
    (inside : ∀ v ∈ l, send v ∈ r)
    (bound : ∀ w ∈ r, B*column l weight send w ≤ A*weight w) :
    B * sum l (fun v => weight v*value (send v)) ≤
    A * sum r (fun w => weight w*value w) := by
  let f := fun v w => value w * (if send v = w then weight v else 0)
  have h : sum l (fun v => weight v*value (send v)) ≤ sum l (fun v => sum r (f v)) := by
    apply le
    intro v hv
    have p := one r (inside v hv) (f v)
    change weight v * value (send v) ≤ sum r (f v)
    simpa [f,Nat.mul_comm] using p
  rw [swap] at h
  refine Nat.le_trans (Nat.mul_le_mul_left B h) ?_
  rw [←scale, ←scale r A]
  apply le
  intro w hw
  change B * sum l (fun v => value w*(if send v = w then weight v else 0)) ≤
    A*(weight w*value w)
  rw [scale, ←Nat.mul_assoc, Nat.mul_comm B (value w), Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left (value w) (bound w hw))
    (Nat.le_of_eq (by ac_rfl))

/-- The lists of large and small launches need not have the same length.
A receiver can in turn appear in the large list. -/
theorem absorb (large small : List Nat) (weight send value cost : Nat → Nat) (A B : Nat)
    (inside : ∀ v ∈ large, send v ∈ large ++ small)
    (pay : ∀ v ∈ large, value v ≤ cost v + value (send v))
    (bound : ∀ w ∈ large ++ small, B*column large weight send w ≤ A*weight w) :
    (B-A)*sum large (fun v => weight v*value v) ≤
      B*sum large (fun v => weight v*cost v) +
      A*sum small (fun w => weight w*value w) := by
  have a := charge large (large ++ small) weight send value A B inside bound
  have append : sum (large ++ small) (fun v => weight v * value v) =
      sum large (fun v => weight v * value v) + sum small (fun v => weight v * value v) := by
    simp [sum]
  rw [append, Nat.mul_add] at a
  have t : sum large (fun v => weight v*value v) ≤
      sum large (fun v => weight v*cost v + weight v*value (send v)) := by
    apply le
    intro v hv
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (pay v hv)
  rw [add] at t
  have b := Nat.mul_le_mul_left B t
  rw [Nat.mul_add] at b
  rw [Nat.sub_mul]
  omega
/-- The receiver list can be charged using only the adjusted integer intervals. -/
theorem compressed (site : Nat → Prop) (floor D n : Nat)
    (large small : List Nat) (weight send delay q : Nat → Nat) (A B : Nat)
    (decr : ∀ a b, a ≤ b → q b ≤ q a)
    (ok : ∀ v ∈ small, 32768 < v)
    (inside : ∀ v ∈ large, send v ∈ large ++ small)
    (drops : ∀ v ∈ large, Drop site floor v (delay v) (send v))
    (bound : ∀ w ∈ large ++ small, B*column large weight send w ≤ A*weight w) :
    (B-A)*sum large (fun v => weight v*count site floor D v q n) ≤
      B*sum large (fun v => weight v*(delay v*q 0)) +
      A*sum small (fun w => weight w*total (pay (Adjusted D w) q) 0 n) := by
  have a := absorb large small weight send (fun v => count site floor D v q n)
    (fun v => delay v*q 0) A B inside (fun v hv => transfer (drops v hv) q decr n) bound
  refine Nat.le_trans a (Nat.add_le_add_left (Nat.mul_le_mul_left A ?_) _)
  exact le small (fun w hw => Nat.mul_le_mul_left (weight w) (adjusted_count (ok w hw) q n))

end Collatz.RestartStudy.VisitCharge
