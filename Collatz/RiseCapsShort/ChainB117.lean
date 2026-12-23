import Collatz.RiseCapsShort.ChainB116

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk5_ok : checkTree729 checkPot7Unit 3645 pot7Sub5 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
