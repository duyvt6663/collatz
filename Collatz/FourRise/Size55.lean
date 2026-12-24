import Collatz.FourRise.Batch
import Collatz.FourRise.Verify

/-! Kernel evaluation for four rises below 2^55. -/
namespace Collatz.FourRise.Size55

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 55 70 17 4

theorem inv : checkInv table 127 72 = true := by decide +kernel
theorem keys : checkKeys table 127 72 55 = true := by decide +kernel

fourCheck table 55 70 55 from 0 to 3025 budget 12500 as square

theorem cap55 : Cap 55 70 :=
  search_sound (t := table) (r := 55) ⟨by decide, by decide, by decide, inv, keys⟩ square

end Collatz.FourRise.Size55
