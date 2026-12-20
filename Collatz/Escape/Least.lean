import Collatz.Escape.Full
import Collatz.Escape.Period

/-!
# A necessary condition for the least counterexample

Every least failure of the original conjecture wins the ordinary comparison
up to the first possible nontrivial period. Wherever the weighted rule agrees,
the same start must win all those weighted tests. The verification floor is
an explicit hypothesis. The all-start integer checks are separate.
-/

namespace Collatz.Escape
open Cycles

theorem least_unjoined {x : ℕ} (hr : ¬ReachesOne x) (hv : VerifiedBelow x) (n : ℕ) :
    unjoined x n :=
  fun y hy lt i j _ _ e => hr (reach_of_meet ⟨i,j,e⟩ (hv y hy lt))

/-- A rival from the same start matters only if it visits strictly earlier.
This is why the period bound is needed only through n, not through 2*n. -/
theorem least_first (hV : VerifiedBelow (2^71)) {x n : ℕ} (hx : 0 < x)
    (hr : ¬ReachesOne x) (hv : VerifiedBelow x) (hn : n < 114208327604) :
    firstOrigin x n := by
  have hl : 2^71 ≤ x := le_of_not_gt fun lt => hr (hV x hx lt)
  have hc := clear_before_period hV (show 1 < x by omega) hn (least_unjoined hr hv n)
  refine ⟨hx,by omega,rfl,?_⟩
  intro y m hy hm e
  rcases lt_trichotomy x y with lt | eq | gt
  · exact Or.inl lt
  · subst y
    refine Or.inr ⟨rfl,le_of_not_gt fun lt => ?_⟩
    exact lt.ne (hc x hx le_rfl m n lt.le le_rfl e).2
  · exact (least_unjoined hr hv (2*n) y hy gt n m (by omega) hm e.symm).elim

theorem least_competes (hV : VerifiedBelow (2^71)) {x n : ℕ} (hx : 0 < x)
    (hr : ¬ReachesOne x) (hv : VerifiedBelow x) (hn : n < 114208327604)
    (hs : separated (2^71) n) : competes x n :=
  (competes_iff_firstOrigin hx (le_of_not_gt fun lt => hr (hV x hx lt)) hs).mpr
    (least_first hV hx hr hv hn)

/-- To extend a verified interval, a different witness date may be used
for each start. The missing rejection condition is explicit. -/
theorem extend_verified (hV : VerifiedBelow (2^71)) {B : ℕ}
    (reject : ∀ x : ℕ, 2^71 ≤ x → x ≤ B → ∃ n, n < 114208327604 ∧ ¬firstOrigin x n) :
    VerifiedBelow (B+1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx hb
    by_contra hr
    have hl : 2^71 ≤ x := le_of_not_gt fun lt => hr (hV x hx lt)
    obtain ⟨n,hn,h⟩ := reject x hl (by omega)
    exact h (least_first hV hx hr (fun y hy lt => ih y lt hy (by omega)) hn)

/-- The comparison hypothesis can be supplied by the Lean separation
theorem or by a stronger comparison checked independently. -/
theorem extend_by_competition (hV : VerifiedBelow (2^71)) {B N : ℕ}
    (hn : N < 114208327604)
    (agree : ∀ x n : ℕ, 2^71 ≤ x → n ≤ N → (competes x n ↔ firstOrigin x n))
    (reject : ∀ x : ℕ, 2^71 ≤ x → x ≤ B → ∃ n ≤ N, ¬competes x n) :
    VerifiedBelow (B+1) := by
  apply extend_verified hV
  intro x hl hb
  obtain ⟨n,he,hr⟩ := reject x hl hb
  exact ⟨n,he.trans_lt hn,fun a => hr ((agree x n hl he).mpr a)⟩

end Collatz.Escape
