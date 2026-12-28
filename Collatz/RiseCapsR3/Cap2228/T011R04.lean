import Collatz.RiseCapsR3.Cap2228.T011Tab
import Collatz.RiseCapsR3.Cap2228.T011R02

namespace Collatz.RiseCapsR3.Cap2228.T011
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1301 to 1331 step 14 as rPart4_s1

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1331 to 1362 step 14 as rPart4_s2

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1362 to 1394 step 15 as rPart4_s3

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1394 to 1428 step 16 as rPart4_s4

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1428 to 1463 step 16 as rPart4_s5

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1463 to 1500 step 17 as rPart4_s6

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1500 to 1539 step 18 as rPart4_s7

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1539 to 1581 step 20 as rPart4_s8

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1581 to 1627 step 21 as rPart4_s9

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1627 to 1677 step 23 as rPart4_s10

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1677 to 1733 step 26 as rPart4_s11

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1733 to 1798 step 29 as rPart4_s12

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1798 to 1879 step 35 as rPart4_s13

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 1879 to 2003 step 46 as rPart4_s14

r3SideRPart pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 from 2003 to 2226 step 90 as rPart4_s15

theorem rPart4 : CertSideR3 pt 2228 2246 1 160 160 true 92 54 34 21 2246 1 1301 2226 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) rPart4_s15)))

end Collatz.RiseCapsR3.Cap2228.T011
