import Collatz.RiseCapsShort.ChainC115

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pot7_chunk8_ok : checkTree729 checkPot7Unit 5832 pot7Sub8 = true := by decide +kernel


end Collatz.MultiLagOrderedCoverage
