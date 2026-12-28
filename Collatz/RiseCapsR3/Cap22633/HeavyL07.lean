import Collatz.RiseCapsR3.Cap22633.T026Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.Batch006
import Collatz.RiseCapsR3.Cap22633.Batch007
import Collatz.RiseCapsR3.Cap22633.Batch008
import Collatz.RiseCapsR3.Cap22633.T066Tab
import Collatz.RiseCapsR3.Cap22633.T073R01

/-! Left-side certificates of one heavy table, in a file of their own so that they are compiled after the lighter files. -/

namespace Collatz.RiseCapsR3.Cap22633.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideLPart pt 22633 22660 5248 15871 false 24 3322 1944 34 1 17404 3323 1 17404 from 0 to 2 step 1 as lPart1_s1

r3SideLPart pt 22633 22660 5248 15871 false 24 3322 1944 34 1 17404 3323 1 17404 from 2 to 4 step 1 as lPart1_s2

r3SideLPart pt 22633 22660 5248 15871 false 24 3322 1944 34 1 17404 3323 1 17404 from 4 to 6 step 1 as lPart1_s3

theorem lPart1 : CertSideL3 pt 22633 22660 5248 15871 false 24 3322 1944 34 1 17404 3323 1 17404 0 6 :=
  (CertSideL3.join (CertSideL3.join lPart1_s1 lPart1_s2) lPart1_s3)

end Collatz.RiseCapsR3.Cap22633.T026
