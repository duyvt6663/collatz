import Collatz.RiseCapsR3.Cap14197.T021Tab

namespace Collatz.RiseCapsR3.Cap14197.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2599 to 2674 step 37 as rPart4_s1

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2674 to 2749 step 37 as rPart4_s2

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2749 to 2824 step 37 as rPart4_s3

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2824 to 2899 step 37 as rPart4_s4

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2899 to 2974 step 37 as rPart4_s5

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2974 to 3049 step 37 as rPart4_s6

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 3049 to 3124 step 37 as rPart4_s7

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 3124 to 3199 step 37 as rPart4_s8

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 3199 to 3274 step 37 as rPart4_s9

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 3274 to 3349 step 37 as rPart4_s10

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 3349 to 3424 step 37 as rPart4_s11

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 3424 to 3452 step 37 as rPart4_s12

theorem rPart4 : CertSideR3 pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 2599 3452 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)))

end Collatz.RiseCapsR3.Cap14197.T021
