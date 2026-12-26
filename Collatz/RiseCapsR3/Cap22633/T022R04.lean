import Collatz.RiseCapsR3.Cap22633.T022Tab

namespace Collatz.RiseCapsR3.Cap22633.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 18762 to 19362 step 128 as rPart4_s1

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 19362 to 19962 step 128 as rPart4_s2

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 19962 to 20562 step 128 as rPart4_s3

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 20562 to 21162 step 128 as rPart4_s4

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 21162 to 21762 step 128 as rPart4_s5

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 21762 to 22362 step 128 as rPart4_s6

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 22362 to 22471 step 128 as rPart4_s7

theorem rPart4 : CertSideR3 pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 18762 22471 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) rPart4_s7))

end Collatz.RiseCapsR3.Cap22633.T022
