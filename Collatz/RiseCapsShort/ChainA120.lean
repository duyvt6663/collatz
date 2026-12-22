import Collatz.RiseCapsShort.ChainA119

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk1_ok : checkTree729 checkPot7Unit 729 pot7Sub1 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
