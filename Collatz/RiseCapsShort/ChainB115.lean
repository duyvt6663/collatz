import Collatz.RiseCapsShort.ChainB114

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk3_ok : checkTree729 checkPot7Unit 2187 pot7Sub3 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
