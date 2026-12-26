import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap22633.T073R02

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap22633.T078
noncomputable def pt : R3Table :=
  r3Table% 22633 22660 6912 8703 0 13056 1750 1024 34 1 15740 1751 1 19 18 ""
r3SideRPart pt 22633 22660 6912 13056 13056 true 1750 1024 34 10866 15740 1 from 0 to 4875 step 128 as rSeg1
r3SideLPart pt 22633 22660 6912 8703 false 13056 1750 1024 34 1 15740 1751 1 15740 from 0 to 9 step 5 as lPart1
end Collatz.RiseCapsR3.Cap22633.T078

namespace Collatz.RiseCapsR3.Cap22633.T079
noncomputable def pt : R3Table :=
  r3Table% 22633 22660 8704 10751 0 13056 2350 1375 34 1 13948 2351 1 19 17 ""
r3SideRPart pt 22633 22660 8704 13056 13056 true 2350 1375 34 11396 13948 1 from 0 to 2553 step 128 as rSeg1
r3SideLPart pt 22633 22660 8704 10751 false 13056 2350 1375 34 1 13948 2351 1 13948 from 0 to 6 step 4 as lPart1
end Collatz.RiseCapsR3.Cap22633.T079
