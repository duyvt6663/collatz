import Collatz.FourRise.Batch

/-! Auxiliary bound used to remove short first rises in the small-height certificate. -/
namespace Collatz.FourRise.Size35

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 35 48 15 4

theorem inv : checkInv table 85 50 = true := by decide +kernel
theorem keys : checkKeys table 85 50 35 = true := by decide +kernel

fourCheck table 35 48 35 from 0 to 1225 budget 12500 as square

end Collatz.FourRise.Size35
