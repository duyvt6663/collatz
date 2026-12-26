import Collatz.RiseCapsR3.Cap8903.T026Tab

namespace Collatz.RiseCapsR3.Cap8903.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 326 to 337 step 5 as rPart4_s1

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 337 to 349 step 5 as rPart4_s2

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 349 to 361 step 5 as rPart4_s3

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 361 to 374 step 5 as rPart4_s4

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 374 to 387 step 6 as rPart4_s5

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 387 to 401 step 6 as rPart4_s6

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 401 to 416 step 6 as rPart4_s7

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 416 to 432 step 7 as rPart4_s8

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 432 to 449 step 7 as rPart4_s9

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 449 to 467 step 8 as rPart4_s10

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 467 to 487 step 9 as rPart4_s11

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 487 to 510 step 10 as rPart4_s12

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 510 to 538 step 12 as rPart4_s13

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 538 to 575 step 15 as rPart4_s14

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 575 to 728 step 23 as rPart4_s15

theorem rPart4 : CertSideR3 pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 326 728 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) rPart4_s15)))

end Collatz.RiseCapsR3.Cap8903.T026
