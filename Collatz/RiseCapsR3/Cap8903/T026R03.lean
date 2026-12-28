import Collatz.RiseCapsR3.Cap8903.T026Tab
import Collatz.RiseCapsR3.Cap8903.T025R03

namespace Collatz.RiseCapsR3.Cap8903.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 191 to 199 step 3 as rPart3_s1

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 199 to 207 step 3 as rPart3_s2

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 207 to 215 step 3 as rPart3_s3

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 215 to 223 step 3 as rPart3_s4

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 223 to 232 step 4 as rPart3_s5

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 232 to 241 step 4 as rPart3_s6

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 241 to 250 step 4 as rPart3_s7

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 250 to 259 step 4 as rPart3_s8

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 259 to 268 step 4 as rPart3_s9

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 268 to 278 step 4 as rPart3_s10

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 278 to 288 step 4 as rPart3_s11

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 288 to 298 step 4 as rPart3_s12

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 298 to 308 step 4 as rPart3_s13

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 308 to 319 step 5 as rPart3_s14

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 319 to 326 step 5 as rPart3_s15

theorem rPart3 : CertSideR3 pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 191 326 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) rPart3_s15)))

end Collatz.RiseCapsR3.Cap8903.T026
