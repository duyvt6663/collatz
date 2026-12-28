import Collatz.RiseCapsStaticR3Builder
import Collatz.RiseCapsR3.Cap5582.T021R04

open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

namespace Collatz.RiseCapsR3.Cap5582.T022
noncomputable def pt : R3Table :=
  r3Table% 5582 5604 2688 3839 0 896 1298 760 34 1 2913 1290 10 20 18 "14426e01d042a03d8;f5b935be046603ef;da30dfcd04660466;20b608a53057e0476;1c7e76532065a0697;3ead4ae0c067803b0;3a69281a1082604a7;858bb1e6088003a5;146dd02f3098404c9"
r3SideRPart pt 5582 5604 2688 896 896 true 1298 760 34 976 2913 10 from 0 to 56 step 13 as rSeg1_s1
r3SideRPart pt 5582 5604 2688 896 896 true 1298 760 34 976 2913 10 from 56 to 81 step 11 as rSeg1_s2
r3SideRPart pt 5582 5604 2688 896 896 true 1298 760 34 976 2913 10 from 81 to 105 step 11 as rSeg1_s3
r3SideRPart pt 5582 5604 2688 896 896 true 1298 760 34 976 2913 10 from 105 to 129 step 11 as rSeg1_s4
r3SideRPart pt 5582 5604 2688 896 896 true 1298 760 34 976 2913 10 from 129 to 153 step 11 as rSeg1_s5
r3SideRPart pt 5582 5604 2688 896 896 true 1298 760 34 976 2913 10 from 153 to 177 step 11 as rSeg1_s6
r3SideRPart pt 5582 5604 2688 896 896 true 1298 760 34 976 2913 10 from 177 to 194 step 11 as rSeg1_s7
theorem rSeg1 : CertSideR3 pt 5582 5604 2688 896 896 true 1298 760 34 976 2913 10 0 194 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rSeg1_s1 rSeg1_s2) (CertSideR3.join rSeg1_s3 rSeg1_s4)) (CertSideR3.join (CertSideR3.join rSeg1_s5 rSeg1_s6) rSeg1_s7))
-- One command per residue of A: a block of 10 consecutive values in one kernel evaluation keeps
-- every intermediate number alive and needs about 10 times the memory.

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 1 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r0

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 2 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r1

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 3 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r2

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 4 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r3

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 5 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r4

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 6 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r5

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 7 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r6

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 8 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r7

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 9 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r8

r3SideLPart pt 5582 5604 2688 3839 false 896 1298 760 34 10 2913 1290 1 2913 from 0 to 3 step 9 as lPart1_r9
end Collatz.RiseCapsR3.Cap5582.T022
