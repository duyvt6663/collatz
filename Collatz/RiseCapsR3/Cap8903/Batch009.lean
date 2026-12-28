import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap8903.Batch007

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap8903.T018
noncomputable def pt : R3Table :=
  r3Table% 8903 8929 2688 6911 0 24 1705 998 34 1 6234 1704 3 20 19 "3b315d3a602080091;15d35bc5c0469003e;170e0d0cf0667007e;19558455207990076;2913c801b0cd6001c;d4f30e8d0f250083;2476051e410ba0019;1110ac5ff12670054;1e1f9b83e126d0083;12b18afd613420086;21ae8723e16a80057;33d527e9f1762008b"
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 0 to 192 step 70 as rSeg1_s1
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 192 to 369 step 70 as rSeg1_s2
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 369 to 546 step 70 as rSeg1_s3
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 546 to 723 step 70 as rSeg1_s4
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 723 to 900 step 70 as rSeg1_s5
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 900 to 1077 step 70 as rSeg1_s6
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 1077 to 1254 step 70 as rSeg1_s7
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 1254 to 1431 step 70 as rSeg1_s8
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 1431 to 1608 step 70 as rSeg1_s9
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 1608 to 1785 step 70 as rSeg1_s10
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 1785 to 1962 step 70 as rSeg1_s11
r3SideRPart pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 from 1962 to 2071 step 70 as rSeg1_s12
theorem rSeg1 : CertSideR3 pt 8903 8929 2688 24 159 false 1705 998 34 22 6234 3 0 2071 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) (CertSideR3.join rSeg1_s7 rSeg1_s8))) (CertSideR3.join (CertSideR3.join rSeg1_s9 rSeg1_s10) (CertSideR3.join rSeg1_s11 rSeg1_s12)))
-- One command per residue of A: a block of 3 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 3 times the memory.

r3SideLPart pt 8903 8929 2688 6911 false 24 1705 998 34 1 6234 1704 1 6234 from 0 to 4 step 1 as lPart1_r0

r3SideLPart pt 8903 8929 2688 6911 false 24 1705 998 34 2 6234 1704 1 6234 from 0 to 4 step 1 as lPart1_r1

r3SideLPart pt 8903 8929 2688 6911 false 24 1705 998 34 3 6234 1704 1 6234 from 0 to 4 step 1 as lPart1_r2
end Collatz.RiseCapsR3.Cap8903.T018
