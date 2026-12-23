import Collatz.RiseCapsShort.ChainB117

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem nmSub2_ok : checkAllCertBST checkNmTuple nmSub2 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
