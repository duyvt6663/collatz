import Collatz.FourRise.Batch

/-! Kernel evaluations for four rises below 2^125. -/
namespace Collatz.FourRise.Size125

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 125 144 20 6

theorem inv : checkInv table 271 146 = true := by decide +kernel
theorem keys : checkKeys table 271 146 126 = true := by decide +kernel

fourCheck table 125 144 126 from 0 to 15625 budget 29500 as square

end Collatz.FourRise.Size125
