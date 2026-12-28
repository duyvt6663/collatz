import Collatz.RiseCapsR3.Cap14197.T021Tab
import Collatz.RiseCapsR3.Cap14197.T020R03

namespace Collatz.RiseCapsR3.Cap14197.T021
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 1744 to 1819 step 37 as rPart3_s1

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 1819 to 1894 step 37 as rPart3_s2

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 1894 to 1969 step 37 as rPart3_s3

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 1969 to 2044 step 37 as rPart3_s4

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2044 to 2119 step 37 as rPart3_s5

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2119 to 2194 step 37 as rPart3_s6

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2194 to 2269 step 37 as rPart3_s7

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2269 to 2344 step 37 as rPart3_s8

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2344 to 2419 step 37 as rPart3_s9

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2419 to 2494 step 37 as rPart3_s10

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2494 to 2569 step 37 as rPart3_s11

r3SideRPart pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 from 2569 to 2599 step 37 as rPart3_s12

theorem rPart3 : CertSideR3 pt 14197 14227 3840 64 383 false 2461 1440 34 21 10376 3 1744 2599 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)))

end Collatz.RiseCapsR3.Cap14197.T021
