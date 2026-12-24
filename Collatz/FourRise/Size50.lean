import Collatz.FourRise.Batch
import Collatz.FourRise.Verify

/-! Kernel evaluation for four rises below 2^50. -/
namespace Collatz.FourRise.Size50

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 50 65 17 4

theorem inv : checkInv table 117 67 = true := by decide +kernel
theorem keys : checkKeys table 117 67 50 = true := by decide +kernel

fourCheck table 50 65 50 from 0 to 2500 budget 12500 as square

theorem cap50 : Cap 50 65 :=
  search_sound (t := table) (r := 50) ⟨by decide, by decide, by decide, inv, keys⟩ square

end Collatz.FourRise.Size50
