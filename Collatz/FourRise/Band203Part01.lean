import Collatz.FourRise.Masks203
import Collatz.FourRise.SliceBatch

namespace Collatz.FourRise.Slice.Size203

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceBand table 203 223 206 8 202 layers from 2 to 11 budget 14500 as band2
sliceBand table 203 223 206 8 202 layers from 11 to 24 budget 75000 as band11

end Collatz.FourRise.Slice.Size203
