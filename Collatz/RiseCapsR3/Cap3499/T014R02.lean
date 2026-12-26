import Collatz.RiseCapsR3.Cap3499.T014Tab
import Collatz.RiseCapsR3.Cap3499.T012R02

namespace Collatz.RiseCapsR3.Cap3499.T014
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 724 to 745 step 10 as rPart2_s1

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 745 to 766 step 9 as rPart2_s2

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 766 to 786 step 9 as rPart2_s3

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 786 to 806 step 9 as rPart2_s4

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 806 to 825 step 9 as rPart2_s5

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 825 to 844 step 8 as rPart2_s6

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 844 to 862 step 8 as rPart2_s7

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 862 to 880 step 8 as rPart2_s8

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 880 to 898 step 8 as rPart2_s9

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 898 to 915 step 8 as rPart2_s10

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 915 to 932 step 8 as rPart2_s11

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 932 to 949 step 7 as rPart2_s12

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 949 to 965 step 7 as rPart2_s13

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 965 to 981 step 7 as rPart2_s14

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 981 to 997 step 7 as rPart2_s15

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 997 to 1013 step 7 as rPart2_s16

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1013 to 1024 step 7 as rPart2_s17

theorem rPart2 : CertSideR3 pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 724 1024 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) rPart2_s17)

end Collatz.RiseCapsR3.Cap3499.T014
