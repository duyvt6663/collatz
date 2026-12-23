import Collatz.RiseCapsShort.ChainC117

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem ozSub1_ok : checkAllCertBST checkOzTuple ozSub1 = true := by decide +kernel

end Collatz.MultiLagOrderedCoverage
