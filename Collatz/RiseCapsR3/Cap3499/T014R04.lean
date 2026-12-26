import Collatz.RiseCapsR3.Cap3499.T014Tab
import Collatz.RiseCapsR3.Cap3499.Batch003

namespace Collatz.RiseCapsR3.Cap3499.T014
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1254 to 1267 step 5 as rPart4_s1

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1267 to 1280 step 6 as rPart4_s2

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1280 to 1293 step 6 as rPart4_s3

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1293 to 1306 step 6 as rPart4_s4

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1306 to 1319 step 6 as rPart4_s5

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1319 to 1332 step 6 as rPart4_s6

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1332 to 1345 step 6 as rPart4_s7

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1345 to 1358 step 6 as rPart4_s8

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1358 to 1371 step 6 as rPart4_s9

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1371 to 1384 step 6 as rPart4_s10

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1384 to 1397 step 6 as rPart4_s11

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1397 to 1410 step 6 as rPart4_s12

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1410 to 1423 step 6 as rPart4_s13

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1423 to 1437 step 6 as rPart4_s14

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1437 to 1451 step 6 as rPart4_s15

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1451 to 1465 step 6 as rPart4_s16

r3SideRPart pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 from 1465 to 1472 step 6 as rPart4_s17

theorem rPart4 : CertSideR3 pt 3499 3519 1 384 384 true 234 137 34 22 1493 1 1254 1472 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) rPart4_s17)

end Collatz.RiseCapsR3.Cap3499.T014
