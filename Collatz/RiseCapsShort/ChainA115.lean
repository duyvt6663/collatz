import Collatz.RiseCapsShort.ChainA114
import Collatz.MultiLagKernel

namespace Collatz.MultiLagOrderedCoverage

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem certifiedPassKey_counts :
    countPassBaseKeys 7 = 496 ∧
    countPassTriples 7 = 1272 ∧
    countPassBaseKeys 6 = 270 ∧
    countPassTriples 6 = 681 := by decide +kernel


theorem nmPivots_ok :
    (checkNmTuple 6 1769 3 6 &&
     checkNmTuple 5 610 3 6 &&
     checkNmTuple 7 3392 5 10) = true := by decide +kernel


theorem ozPivot_ok : checkOzTuple 5 610 3 4 = true := by decide +kernel


theorem validInvChain_inv7Ge2 : ValidInvChain 19683 2 inv7Ge2 := by
  dsimp [inv7Ge2, ValidInvChain]
  decide +kernel


set_option exponentiation.threshold 1000 in
theorem pow_49153_400_lt : 49153 ^ 400 < 2 ^ 634 * 16384 ^ 400 := by decide +kernel


end Collatz.MultiLagOrderedCoverage
