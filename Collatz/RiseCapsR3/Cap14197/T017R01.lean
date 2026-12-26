import Collatz.RiseCapsR3.Cap14197.T017Tab
import Collatz.RiseCapsR3.Cap14197.T016R01

namespace Collatz.RiseCapsR3.Cap14197.T017
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 0 to 101 step 37 as rPart1_s1

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 101 to 176 step 37 as rPart1_s2

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 176 to 251 step 37 as rPart1_s3

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 251 to 326 step 37 as rPart1_s4

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 326 to 401 step 37 as rPart1_s5

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 401 to 476 step 37 as rPart1_s6

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 476 to 551 step 37 as rPart1_s7

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 551 to 626 step 37 as rPart1_s8

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 626 to 701 step 37 as rPart1_s9

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 701 to 776 step 37 as rPart1_s10

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 776 to 851 step 37 as rPart1_s11

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 851 to 895 step 37 as rPart1_s12

theorem rPart1 : CertSideR3 pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 0 895 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)))

end Collatz.RiseCapsR3.Cap14197.T017
