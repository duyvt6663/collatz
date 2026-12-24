import Collatz.FourRise.Batch
import Collatz.FourRise.Verify

/-! Kernel evaluation for four rises below 2^42. -/
namespace Collatz.FourRise.Size42

set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

noncomputable def table := fourData% 42 55 15 4

theorem inv : checkInv table 99 57 = true := by decide +kernel
theorem keys : checkKeys table 99 57 42 = true := by decide +kernel

fourCheck table 42 55 42 from 0 to 1764 budget 12500 as square

theorem cap42 : Cap 42 55 :=
  search_sound (t := table) (r := 42) ⟨by decide, by decide, by decide, inv, keys⟩ square

end Collatz.FourRise.Size42
