import Collatz.RiseCapsShort.ChainA118

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk0_ok : checkTree729 checkPot7Unit 0 pot7Sub0 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
