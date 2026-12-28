import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap2228.T011R01

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap2228.T010
noncomputable def pt : R3Table :=
  r3Table% 2228 2246 384 1791 0 24 249 146 32 1 1863 250 1 19 17 "7fc6991601290075;860557b704520026;a8c435df05810068"
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 0 to 220 step 88 as rSeg1_s1
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 220 to 397 step 88 as rSeg1_s2
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 397 to 574 step 88 as rSeg1_s3
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 574 to 751 step 88 as rSeg1_s4
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 751 to 928 step 88 as rSeg1_s5
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 928 to 1105 step 88 as rSeg1_s6
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 1105 to 1282 step 88 as rSeg1_s7
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 1282 to 1459 step 88 as rSeg1_s8
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 1459 to 1636 step 88 as rSeg1_s9
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 1636 to 1813 step 88 as rSeg1_s10
r3SideRPart pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 from 1813 to 1844 step 88 as rSeg1_s11
theorem rSeg1 : CertSideR3 pt 2228 2246 384 24 159 false 249 146 32 20 1863 1 0 1844 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) (CertSideR3.join rSeg1_s7 rSeg1_s8))) (CertSideR3.join (CertSideR3.join rSeg1_s9 rSeg1_s10) rSeg1_s11))
r3SideLPart pt 2228 2246 384 1791 false 24 249 146 32 1 1863 250 1 1863 from 0 to 8 step 10 as lPart1
end Collatz.RiseCapsR3.Cap2228.T010
