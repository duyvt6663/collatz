import Between
import Counterexample
import Division
import FourValleys
import FutureValley
import Hanson
import Leg
import LongThree
import LongTwo
import ManyBounds
import ManyChain
import ManyDates
import ManyFar
import ManyFinite
import ManyGap
import ManyHeight
import ManyLong
import ManyNear
import ManyObstruction
import ManyPath
import ManyPrefix
import ManyRotate
import ManySmall
import ManyTail
import ManyThirteen
import ManyWindow
import MinExists
import RangeBridge
import RhinClosed
import RhinExplicit
import ShortThree
import ShortTwo
import SinglePath
import Size
import Small
import SmallThree
import SmallTwo
import ThreeBounds
import ThreeDates
import ThreeMinima
import TwoBounds
import TwoMinima
import Weight

/-! Referee's audit file (Linh's Claude agent). Written independently of the packages' own Audit files. -/

-- 1. The headline statements, restated by hand against `Collatz/Statements.lean`.
example : Collatz.NoMCyclesUpTo 13 := ManyRise.up_to_thirteen
example : ∀ m ≤ 13, ∀ n > 2, ¬ Collatz.IsMCycle m n := ManyRise.up_to_thirteen
example : ∀ x : ℕ, ¬ Collatz.IsMCycle 2 x := TwoRise.no_two
example : ∀ x : ℕ, ¬ Collatz.IsMCycle 3 x := ThreeRise.no_three
example (u₀ u₁ u₂ : ℤ) (h : 2 ≤ max u₁.natAbs u₂.natAbs) :
    (1 / (2 * (10 : ℝ) ^ 306)) * Real.rpow ((max u₁.natAbs u₂.natAbs : ℕ) : ℝ) (-(133 / 10 : ℝ)) ≤
      |(u₀ : ℝ) + (u₁ : ℝ) * Real.log 2 + (u₂ : ℝ) * Real.log 3| :=
  OneRise.linear_form u₀ u₁ u₂ h

-- 2. The definition is not vacuous: the trivial cycle is a cycle with exactly one local minimum,
--    so "no cycle with m minima" is a real restriction and the bound `n > 2` matters.
example : Collatz.IsMCycle 1 1 := ⟨by decide, 2, by decide, by decide, by decide, by decide⟩
example : Collatz.IsMCycle 1 2 := ⟨by decide, 2, by decide, by decide, by decide, by decide⟩
example : ¬ Collatz.NoMCyclesUpTo 13 → False := fun h => h ManyRise.up_to_thirteen

-- 3. Statements in full and the definitions they use.
#print Collatz.IsMCycle
#print Collatz.NoMCyclesUpTo
#print ManyRise.Chain
#print ManyRise.Period
#print ManyRise.Constraints
#print ManyRise.Eligible
#print ManyRise.CyclicWitness
#print ManyRise.Escapes
#print ManyRise.candidate
#print ManyRise.passes
#print ManyRise.H
#print ManyRise.oddCap
#check @Hanson.all_n
#check @Hanson.rangeLCM_le_three_pow
#check @OneRise.linear_form
#check @OneRise.log_gap
#check @TwoRise.no_two
#check @TwoRise.up_to_two
#check @TwoRise.permanent
#check @TwoRise.bounded_returns
#check @ThreeRise.no_three
#check @ThreeRise.up_to_three
#check @ThreeRise.any_four
#check @ThreeRise.four_on_every_tail
#check @ManyRise.cycle_bounds
#check @ManyRise.exact_test
#check @ManyRise.through_iff
#check @ManyRise.up_to_thirteen
#check @ManyRise.miss_iff
#check @ManyRise.bounded_returns
#check @ManyRise.all_tests_iff
#check @ManyRise.conjecture_iff
#check @ManyRise.repeat_minima
#check @ManyRise.fourteen_distinct
#check @ManyRise.every_tail
#check @ManyRise.descent_iff
#check @ManyRise.obstruction
#check @ManyRise.false_positives
#check @ManyRise.prefix_obstruction
#check @ManyRise.boundary_example

-- 4. Axioms.
#print axioms Hanson.all_n
#print axioms Hanson.rangeLCM_le_three_pow
#print axioms OneRise.linear_form
#print axioms OneRise.log_gap
#print axioms TwoRise.no_two
#print axioms TwoRise.up_to_two
#print axioms TwoRise.permanent
#print axioms TwoRise.bounded_returns
#print axioms ThreeRise.no_three
#print axioms ThreeRise.up_to_three
#print axioms ThreeRise.any_four
#print axioms ThreeRise.four_on_every_tail
#print axioms ManyRise.cycle_bounds
#print axioms ManyRise.exact_test
#print axioms ManyRise.through_iff
#print axioms ManyRise.up_to_thirteen
#print axioms ManyRise.miss_iff
#print axioms ManyRise.bounded_returns
#print axioms ManyRise.all_tests_iff
#print axioms ManyRise.conjecture_iff
#print axioms ManyRise.repeat_minima
#print axioms ManyRise.fourteen_distinct
#print axioms ManyRise.every_tail
#print axioms ManyRise.descent_iff
#print axioms ManyRise.obstruction
#print axioms ManyRise.false_positives
#print axioms ManyRise.prefix_obstruction
#print axioms ManyRise.boundary_example
