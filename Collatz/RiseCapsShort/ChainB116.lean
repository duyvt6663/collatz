import Collatz.RiseCapsShort.ChainB115

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk4_ok : checkTree729 checkPot7Unit 2916 pot7Sub4 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
