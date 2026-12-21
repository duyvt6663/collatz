import FourValleys
#print Collatz.T
#print Collatz.T₁
#print Collatz.IsMCycle
#print Collatz.NoMCyclesUpTo
#print Collatz.ReachesOne
#print TwoRise.Leg
#print TwoRise.Valley
#print ThreeRise.Consecutive
#check ThreeRise.height
#check ThreeRise.close_gap
#check ThreeRise.three_legs
#check ThreeRise.no_three
#check ThreeRise.up_to_three
#check ThreeRise.permanent
#check ThreeRise.bounded_returns
#check ThreeRise.any_four
#check ThreeRise.four_on_every_tail

example : Collatz.NoMCyclesUpTo 3 := ThreeRise.up_to_three
example : ¬ ∃ x, Collatz.IsMCycle 3 x := fun ⟨x,hx⟩ => ThreeRise.no_three x hx
example : Collatz.T₁^[6] 1 = 1 ∧ ¬ Collatz.IsMCycle 3 1 := ⟨rfl, ThreeRise.no_three 1⟩

#print axioms ThreeRise.short
#print axioms ThreeRise.small_return
#print axioms ThreeRise.long_impossible
#print axioms ThreeRise.three_legs
#print axioms ThreeRise.no_three
#print axioms ThreeRise.up_to_three
#print axioms ThreeRise.permanent
#print axioms ThreeRise.bounded_returns
#print axioms ThreeRise.any_four
#print axioms ThreeRise.four_on_every_tail
