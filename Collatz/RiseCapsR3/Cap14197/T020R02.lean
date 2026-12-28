import Collatz.RiseCapsR3.Cap14197.T020Tab
import Collatz.RiseCapsR3.Cap14197.T019R02

namespace Collatz.RiseCapsR3.Cap14197.T020
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 808 to 883 step 37 as rPart2_s1

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 883 to 958 step 37 as rPart2_s2

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 958 to 1033 step 37 as rPart2_s3

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1033 to 1108 step 37 as rPart2_s4

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1108 to 1183 step 37 as rPart2_s5

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1183 to 1258 step 37 as rPart2_s6

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1258 to 1333 step 37 as rPart2_s7

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1333 to 1408 step 37 as rPart2_s8

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1408 to 1483 step 37 as rPart2_s9

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1483 to 1558 step 37 as rPart2_s10

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 1558 to 1590 step 37 as rPart2_s11

theorem rPart2 : CertSideR3 pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 808 1590 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap14197.T020
