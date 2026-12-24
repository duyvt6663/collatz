import Collatz.FourRise.Batch
import Collatz.FourRise.Verify

/-! Kernel evaluation for four rises below 2^46. -/
namespace Collatz.FourRise.Size46

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 46 62 18 4

theorem inv : checkInv table 110 64 = true := by decide +kernel
theorem keys : checkKeys table 110 64 46 = true := by decide +kernel

fourCheck table 46 62 46 from 0 to 2116 budget 12500 as square

theorem cap46 : Cap 46 62 :=
  search_sound (t := table) (r := 46) ⟨by decide, by decide, by decide, inv, keys⟩ square

end Collatz.FourRise.Size46
