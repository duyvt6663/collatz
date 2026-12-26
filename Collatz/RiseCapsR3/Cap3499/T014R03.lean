import Collatz.RiseCapsR3.Cap3499.T014Tab

namespace Collatz.RiseCapsR3.Cap3499.T014
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1024 to 1039 step 7 as rPart3_s1

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1039 to 1054 step 7 as rPart3_s2

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1054 to 1069 step 7 as rPart3_s3

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1069 to 1084 step 6 as rPart3_s4

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1084 to 1098 step 6 as rPart3_s5

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1098 to 1112 step 6 as rPart3_s6

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1112 to 1126 step 6 as rPart3_s7

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1126 to 1140 step 6 as rPart3_s8

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1140 to 1154 step 6 as rPart3_s9

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1154 to 1168 step 6 as rPart3_s10

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1168 to 1181 step 6 as rPart3_s11

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1181 to 1194 step 6 as rPart3_s12

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1194 to 1207 step 6 as rPart3_s13

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1207 to 1220 step 6 as rPart3_s14

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1220 to 1233 step 6 as rPart3_s15

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1233 to 1246 step 6 as rPart3_s16

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1246 to 1254 step 6 as rPart3_s17

theorem rPart3 : CertSideR3 pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 1024 1254 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) rPart3_s17)

end Collatz.RiseCapsR3.Cap3499.T014
