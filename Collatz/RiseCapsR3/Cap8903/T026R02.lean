import Collatz.RiseCapsR3.Cap8903.T026Tab
import Collatz.RiseCapsR3.Cap8903.T025R02

namespace Collatz.RiseCapsR3.Cap8903.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 87 to 94 step 3 as rPart2_s1

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 94 to 101 step 3 as rPart2_s2

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 101 to 108 step 3 as rPart2_s3

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 108 to 115 step 3 as rPart2_s4

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 115 to 122 step 3 as rPart2_s5

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 122 to 129 step 3 as rPart2_s6

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 129 to 136 step 3 as rPart2_s7

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 136 to 143 step 3 as rPart2_s8

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 143 to 150 step 3 as rPart2_s9

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 150 to 157 step 3 as rPart2_s10

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 157 to 165 step 3 as rPart2_s11

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 165 to 173 step 3 as rPart2_s12

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 173 to 181 step 3 as rPart2_s13

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 181 to 189 step 3 as rPart2_s14

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 189 to 191 step 3 as rPart2_s15

theorem rPart2 : CertSideR3 pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 87 191 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) rPart2_s15)))

end Collatz.RiseCapsR3.Cap8903.T026
