import Collatz.RiseCapsR3.Cap14197.T017Tab
import Collatz.RiseCapsR3.Cap14197.T016R02

namespace Collatz.RiseCapsR3.Cap14197.T017
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 895 to 970 step 37 as rPart2_s1

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 970 to 1045 step 37 as rPart2_s2

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1045 to 1120 step 37 as rPart2_s3

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1120 to 1195 step 37 as rPart2_s4

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1195 to 1270 step 37 as rPart2_s5

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1270 to 1345 step 37 as rPart2_s6

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1345 to 1420 step 37 as rPart2_s7

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1420 to 1495 step 37 as rPart2_s8

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1495 to 1570 step 37 as rPart2_s9

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1570 to 1645 step 37 as rPart2_s10

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1645 to 1720 step 37 as rPart2_s11

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1720 to 1764 step 37 as rPart2_s12

theorem rPart2 : CertSideR3 pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 895 1764 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)))

end Collatz.RiseCapsR3.Cap14197.T017
