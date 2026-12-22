import Collatz.RiseCapsShort.ChainC114

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk7_ok : checkTree729 checkPot7Unit 5103 pot7Sub7 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
