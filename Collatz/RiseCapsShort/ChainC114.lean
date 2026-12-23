import Collatz.RiseCapsShort.ChainC113
import Collatz.MultiLagKernel

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk6_ok : checkTree729 checkPot7Unit 4374 pot7Sub6 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
