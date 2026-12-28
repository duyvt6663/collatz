import Collatz.RiseCapsR3.Cap2228.T011Tab
import Collatz.RiseCapsR3.Cap2228.Batch001

namespace Collatz.RiseCapsR3.Cap2228.T011
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 665 to 688 step 11 as rPart2_s1

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 688 to 710 step 10 as rPart2_s2

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 710 to 732 step 10 as rPart2_s3

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 732 to 753 step 10 as rPart2_s4

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 753 to 773 step 9 as rPart2_s5

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 773 to 793 step 9 as rPart2_s6

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 793 to 812 step 9 as rPart2_s7

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 812 to 831 step 9 as rPart2_s8

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 831 to 850 step 9 as rPart2_s9

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 850 to 869 step 9 as rPart2_s10

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 869 to 889 step 9 as rPart2_s11

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 889 to 909 step 9 as rPart2_s12

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 909 to 929 step 9 as rPart2_s13

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 929 to 950 step 9 as rPart2_s14

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 950 to 954 step 10 as rPart2_s15

theorem rPart2 : CertSideR3 pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 665 954 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) rPart2_s15)))

end Collatz.RiseCapsR3.Cap2228.T011
