import Collatz.FourRise.SliceGen

namespace Collatz.FourRise.Slice.Size203

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

noncomputable def table := shortData% 203 223 19 4
noncomputable def layers := screens% 223 23 24

theorem inv : checkInv table 428 225 = true := by decide +kernel

end Collatz.FourRise.Slice.Size203
