import Collatz.RiseCapsR3.Cap22633.T022Tab
import Collatz.RiseCapsR3.Cap22633.T021R03

namespace Collatz.RiseCapsR3.Cap22633.T022
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 12512 to 13112 step 128 as rPart3_s1

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 13112 to 13712 step 128 as rPart3_s2

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 13712 to 14312 step 128 as rPart3_s3

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 14312 to 14912 step 128 as rPart3_s4

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 14912 to 15512 step 128 as rPart3_s5

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 15512 to 16112 step 128 as rPart3_s6

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 16112 to 16712 step 128 as rPart3_s7

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 16712 to 17312 step 128 as rPart3_s8

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 17312 to 17912 step 128 as rPart3_s9

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 17912 to 18512 step 128 as rPart3_s10

r3SideRPart pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 from 18512 to 18762 step 128 as rPart3_s11

theorem rPart3 : CertSideR3 pt 22633 22660 160 24 63 false 112 66 34 22 22492 1 12512 18762 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap22633.T022
