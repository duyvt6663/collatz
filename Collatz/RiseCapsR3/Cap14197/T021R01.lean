import Collatz.RiseCapsR3.Cap14197.T021Tab
import Collatz.RiseCapsR3.Cap14197.T020R01

namespace Collatz.RiseCapsR3.Cap14197.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 0 to 110 step 37 as rPart1_s1

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 110 to 185 step 37 as rPart1_s2

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 185 to 260 step 37 as rPart1_s3

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 260 to 335 step 37 as rPart1_s4

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 335 to 410 step 37 as rPart1_s5

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 410 to 485 step 37 as rPart1_s6

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 485 to 560 step 37 as rPart1_s7

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 560 to 635 step 37 as rPart1_s8

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 635 to 710 step 37 as rPart1_s9

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 710 to 785 step 37 as rPart1_s10

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 785 to 860 step 37 as rPart1_s11

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 860 to 889 step 37 as rPart1_s12

theorem rPart1 : CertSideR3 pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 0 889 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)))

end Collatz.RiseCapsR3.Cap14197.T021
