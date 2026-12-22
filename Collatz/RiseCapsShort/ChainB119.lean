import Collatz.RiseCapsShort.ChainB118

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem nmSub3_ok : checkAllCertBST checkNmTuple nmSub3 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
