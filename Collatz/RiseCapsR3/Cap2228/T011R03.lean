import Collatz.RiseCapsR3.Cap2228.T011Tab
import Collatz.RiseCapsR3.Cap2228.Batch002

namespace Collatz.RiseCapsR3.Cap2228.T011
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 954 to 975 step 10 as rPart3_s1

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 975 to 996 step 10 as rPart3_s2

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 996 to 1018 step 10 as rPart3_s3

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1018 to 1040 step 10 as rPart3_s4

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1040 to 1063 step 10 as rPart3_s5

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1063 to 1086 step 11 as rPart3_s6

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1086 to 1110 step 11 as rPart3_s7

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1110 to 1134 step 11 as rPart3_s8

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1134 to 1159 step 11 as rPart3_s9

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1159 to 1184 step 12 as rPart3_s10

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1184 to 1210 step 12 as rPart3_s11

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1210 to 1237 step 12 as rPart3_s12

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1237 to 1265 step 13 as rPart3_s13

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1265 to 1294 step 13 as rPart3_s14

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1294 to 1301 step 14 as rPart3_s15

theorem rPart3 : CertSideR3 pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 954 1301 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) rPart3_s15)))

end Collatz.RiseCapsR3.Cap2228.T011
