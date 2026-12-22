import Collatz.RiseCapsShort.ChainA116

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem nmSub1_ok : checkAllCertBST checkNmTuple nmSub1 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
