import Collatz.RiseCapsShort.ChainA117

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem pass_keys_all_ok : checkAllPassKeys nmBST ozBST witBST = true := by decide +kernel


end Collatz.MultiLagOrderedCoverage
