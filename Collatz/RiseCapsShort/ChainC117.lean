import Collatz.RiseCapsShort.ChainC116

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem ozSub0_ok : checkAllCertBST checkOzTuple ozSub0 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
