import Collatz.RiseCapsShort.ChainB113
import Collatz.MultiLagKernel

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk2_ok : checkTree729 checkPot7Unit 1458 pot7Sub2 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
