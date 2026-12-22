import Collatz.RiseCapsShort.ChainA115

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem nmSub0_ok : checkAllCertBST checkNmTuple nmSub0 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
