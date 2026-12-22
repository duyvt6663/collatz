import Collatz.FourRise.Masks203
import Collatz.FourRise.SliceBatch

namespace Collatz.FourRise.Slice.Size203

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

sliceCheck (front table 203 223) count 203 batchSize 2 as firstTwo
sliceCheck (codeRow table 428 225 206) count 212 batchSize 29 as entry
sliceLayers table 428 225 202 layers from 0 to 24 batchSize 58 as images

end Collatz.FourRise.Slice.Size203
