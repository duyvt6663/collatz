import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap22633.T073Tab

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap22633.T064
noncomputable def pt : R3Table :=
  r3Table% 22633 22660 13056 13627 0 1792 360 211 34 1 9596 361 1 19 18 ""
r3SideRPart pt 22633 22660 13056 1792 3839 false 360 211 34 9025 9596 1 from 0 to 175 step 43 as rSeg1_s1
r3SideRPart pt 22633 22660 13056 1792 3839 false 360 211 34 9025 9596 1 from 175 to 250 step 35 as rSeg1_s2
r3SideRPart pt 22633 22660 13056 1792 3839 false 360 211 34 9025 9596 1 from 250 to 322 step 35 as rSeg1_s3
r3SideRPart pt 22633 22660 13056 1792 3839 false 360 211 34 9025 9596 1 from 322 to 394 step 35 as rSeg1_s4
r3SideRPart pt 22633 22660 13056 1792 3839 false 360 211 34 9025 9596 1 from 394 to 466 step 35 as rSeg1_s5
r3SideRPart pt 22633 22660 13056 1792 3839 false 360 211 34 9025 9596 1 from 466 to 538 step 35 as rSeg1_s6
r3SideRPart pt 22633 22660 13056 1792 3839 false 360 211 34 9025 9596 1 from 538 to 572 step 35 as rSeg1_s7
theorem rSeg1 : CertSideR3 pt 22633 22660 13056 1792 3839 false 360 211 34 9025 9596 1 0 572 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) rSeg1_s7))
r3SideLPart pt 22633 22660 13056 13627 false 1792 360 211 34 1 9596 361 1 9596 from 0 to 27 step 16 as lPart1
end Collatz.RiseCapsR3.Cap22633.T064

namespace Collatz.RiseCapsR3.Cap22633.T074
noncomputable def pt : R3Table :=
  r3Table% 22633 22660 1792 2687 0 13056 360 211 34 1 20860 361 1 21 19 "217bea55c3e693300;1d6e16a233fe53300;22f4d87df47a93300;59cdb8164ecc3300"
r3SideRPart pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 from 0 to 175 step 43 as rSeg1_s1
r3SideRPart pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 from 175 to 247 step 30 as rSeg1_s2
r3SideRPart pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 from 247 to 303 step 25 as rSeg1_s3
r3SideRPart pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 from 303 to 359 step 26 as rSeg1_s4
r3SideRPart pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 from 359 to 424 step 29 as rSeg1_s5
r3SideRPart pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 from 424 to 504 step 35 as rSeg1_s6
r3SideRPart pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 from 504 to 624 step 46 as rSeg1_s7
r3SideRPart pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 from 624 to 11836 step 85 as rSeg1_s8
theorem rSeg1 : CertSideR3 pt 22633 22660 1792 13056 13056 true 360 211 34 9025 20860 1 0 11836 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) (CertSideR3.join rSeg1_s7 rSeg1_s8)))
r3SideLPart pt 22633 22660 1792 2687 false 13056 360 211 34 1 20860 361 1 20860 from 0 to 25 step 10 as lPart1_s1
r3SideLPart pt 22633 22660 1792 2687 false 13056 360 211 34 1 20860 361 1 20860 from 25 to 50 step 10 as lPart1_s2
r3SideLPart pt 22633 22660 1792 2687 false 13056 360 211 34 1 20860 361 1 20860 from 50 to 58 step 10 as lPart1_s3
theorem lPart1 : CertSideL3 pt 22633 22660 1792 2687 false 13056 360 211 34 1 20860 361 1 20860 0 58 :=
  (CertSideL3.join (CertSideL3.join lPart1_s1 lPart1_s2) lPart1_s3)
end Collatz.RiseCapsR3.Cap22633.T074
