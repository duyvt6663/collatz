import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap3499.T015R04

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap3499.T013
noncomputable def pt : R3Table :=
  r3Table% 3499 3519 1792 2453 0 160 180 106 34 1 1726 181 1 19 16 "1cc3a425e04c60123;7be80fde04c70101;2a98fba8f04c800d1;e8ae656c050b012e;13e0bb0ba05380167;5d0276c4055d00ec;30e86479a056c00d0;f7f6017305bd00a4;48bef2dd05fe00cc;19023b6ee06100115;156000a0b063b00ef"
r3SideRPart pt 3499 3519 1792 160 383 false 180 106 34 1065 1726 1 from 0 to 178 step 53 as rSeg1_s1
r3SideRPart pt 3499 3519 1792 160 383 false 180 106 34 1065 1726 1 from 178 to 286 step 53 as rSeg1_s2
r3SideRPart pt 3499 3519 1792 160 383 false 180 106 34 1065 1726 1 from 286 to 394 step 53 as rSeg1_s3
r3SideRPart pt 3499 3519 1792 160 383 false 180 106 34 1065 1726 1 from 394 to 502 step 53 as rSeg1_s4
r3SideRPart pt 3499 3519 1792 160 383 false 180 106 34 1065 1726 1 from 502 to 610 step 53 as rSeg1_s5
r3SideRPart pt 3499 3519 1792 160 383 false 180 106 34 1065 1726 1 from 610 to 662 step 53 as rSeg1_s6
theorem rSeg1 : CertSideR3 pt 3499 3519 1792 160 383 false 180 106 34 1065 1726 1 0 662 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join rSeg1_s5 rSeg1_s6))
r3SideLPart pt 3499 3519 1792 2453 false 160 180 106 34 1 1726 181 1 1726 from 0 to 10 step 16 as lPart1
end Collatz.RiseCapsR3.Cap3499.T013
