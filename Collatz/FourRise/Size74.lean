import Collatz.FourRise.Batch

/-! Kernel evaluations for four rises below 2^74. -/
namespace Collatz.FourRise.Size74

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 74 89 19 6

theorem inv : checkInv table 165 91 = true := by decide +kernel
theorem keys : checkKeys table 165 91 72 = true := by decide +kernel

fourCheck table 74 89 72 from 0 to 5476 budget 25000 as square

end Collatz.FourRise.Size74
