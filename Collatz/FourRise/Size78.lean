import Collatz.FourRise.Batch

/-! Kernel evaluations for four rises below 2^78. -/
namespace Collatz.FourRise.Size78

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 78 91 17 4

theorem inv : checkInv table 171 93 = true := by decide +kernel
theorem keys : checkKeys table 171 93 76 = true := by decide +kernel

fourCheck table 78 91 76 from 0 to 6084 budget 21000 as square

end Collatz.FourRise.Size78
