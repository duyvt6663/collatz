import Collatz.MCycles.Between

/-! Bookkeeping for an arbitrary number of consecutive rises and falls.
    The parameters after the floor are count, endpoints, odd inputs and total time. -/
namespace ManyRise
open Collatz TwoRise

inductive Chain (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (x : ℕ) : Chain m 0 x x 0 0
  | cons {x y z a b t K D : ℕ} (hx : m ≤ x) (leg : Leg x y a b)
      (rest : Chain m t y z K D) : Chain m (t+1) x z (a+K) (a+b+D)

end ManyRise
