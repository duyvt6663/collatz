import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap5582.T018R03

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap5582.T020
noncomputable def pt : R3Table :=
  r3Table% 5582 5604 1792 3839 0 160 1223 716 34 1 3809 1218 7 20 19 "1d143d6fc02a90304;33ecf08d802e80214;1da049d3f032702e5;1300cd8b0534020f;13b1d1cfa059d0306;2ddbcc8ff06ed00a6;16537a26c07a3017b;77ed69980901024d;23524ac0409ef0375;24ba06c880b38032f;85c49c680b6901eb;1df016eb0c3b0106;2e4ac92e70c8f00f8;161067f500cb90235"
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 0 to 67 step 16 as rSeg1_s1
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 67 to 100 step 16 as rSeg1_s2
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 100 to 133 step 16 as rSeg1_s3
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 133 to 166 step 16 as rSeg1_s4
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 166 to 199 step 16 as rSeg1_s5
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 199 to 232 step 16 as rSeg1_s6
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 232 to 265 step 16 as rSeg1_s7
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 265 to 298 step 16 as rSeg1_s8
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 298 to 331 step 16 as rSeg1_s9
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 331 to 364 step 16 as rSeg1_s10
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 364 to 397 step 16 as rSeg1_s11
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 397 to 430 step 16 as rSeg1_s12
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 430 to 463 step 16 as rSeg1_s13
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 463 to 496 step 16 as rSeg1_s14
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 496 to 529 step 16 as rSeg1_s15
r3SideRPart pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 from 529 to 541 step 16 as rSeg1_s16
theorem rSeg1 : CertSideR3 pt 5582 5604 1792 160 895 false 1223 716 34 23 3809 7 0 541 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) (CertSideR3.join rSeg1_s7 rSeg1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s9 rSeg1_s10) (CertSideR3.join rSeg1_s11 rSeg1_s12)) (CertSideR3.join (CertSideR3.join rSeg1_s13 rSeg1_s14) (CertSideR3.join rSeg1_s15 rSeg1_s16))))
-- One command per residue of A: a block of 7 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 7 times the memory.

r3SideLPart pt 5582 5604 1792 3839 false 160 1223 716 34 1 3809 1218 1 3809 from 0 to 4 step 3 as lPart1_r0

r3SideLPart pt 5582 5604 1792 3839 false 160 1223 716 34 2 3809 1218 1 3809 from 0 to 4 step 3 as lPart1_r1

r3SideLPart pt 5582 5604 1792 3839 false 160 1223 716 34 3 3809 1218 1 3809 from 0 to 4 step 3 as lPart1_r2

r3SideLPart pt 5582 5604 1792 3839 false 160 1223 716 34 4 3809 1218 1 3809 from 0 to 4 step 3 as lPart1_r3

r3SideLPart pt 5582 5604 1792 3839 false 160 1223 716 34 5 3809 1218 1 3809 from 0 to 4 step 3 as lPart1_r4

r3SideLPart pt 5582 5604 1792 3839 false 160 1223 716 34 6 3809 1218 1 3809 from 0 to 4 step 3 as lPart1_r5

r3SideLPart pt 5582 5604 1792 3839 false 160 1223 716 34 7 3809 1218 1 3809 from 0 to 4 step 3 as lPart1_r6
end Collatz.RiseCapsR3.Cap5582.T020
