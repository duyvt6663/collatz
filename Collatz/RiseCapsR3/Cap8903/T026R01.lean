import Collatz.RiseCapsR3.Cap8903.T026Tab
import Collatz.RiseCapsR3.Cap8903.T025R01

namespace Collatz.RiseCapsR3.Cap8903.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 0 to 6 step 2 as rPart1_s1

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 6 to 12 step 2 as rPart1_s2

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 12 to 18 step 2 as rPart1_s3

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 18 to 24 step 2 as rPart1_s4

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 24 to 30 step 2 as rPart1_s5

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 30 to 36 step 2 as rPart1_s6

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 36 to 42 step 2 as rPart1_s7

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 42 to 48 step 2 as rPart1_s8

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 48 to 54 step 2 as rPart1_s9

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 54 to 60 step 2 as rPart1_s10

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 60 to 66 step 2 as rPart1_s11

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 66 to 72 step 2 as rPart1_s12

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 72 to 78 step 2 as rPart1_s13

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 78 to 85 step 3 as rPart1_s14

r3SideRPart pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 from 85 to 87 step 3 as rPart1_s15

theorem rPart1 : CertSideR3 pt 8903 8929 1 896 896 true 558 327 34 3827 8921 7 0 87 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) rPart1_s15)))

end Collatz.RiseCapsR3.Cap8903.T026
