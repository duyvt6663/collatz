import Collatz.FourRise.Batch

/-! A small four-rise bound used after two short rises. -/
namespace Collatz.FourRise.Size38

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 38 51 15 4

theorem inv : checkInv table 91 53 = true := by decide +kernel
theorem keys : checkKeys table 91 53 38 = true := by decide +kernel

fourCheck table 38 51 38 from 0 to 1444 budget 12500 as square

end Collatz.FourRise.Size38
