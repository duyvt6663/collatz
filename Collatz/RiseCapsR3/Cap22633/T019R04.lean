import Collatz.RiseCapsR3.Cap22633.T019Tab
import Collatz.RiseCapsR3.Cap22633.T019R01

namespace Collatz.RiseCapsR3.Cap22633.T019
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 24 63 false 13 8 32 20 22651 1 from 18763 to 19363 step 128 as rPart4_s1

r3SideRPart pt 22633 22660 1 24 63 false 13 8 32 20 22651 1 from 19363 to 19963 step 128 as rPart4_s2

r3SideRPart pt 22633 22660 1 24 63 false 13 8 32 20 22651 1 from 19963 to 20563 step 128 as rPart4_s3

r3SideRPart pt 22633 22660 1 24 63 false 13 8 32 20 22651 1 from 20563 to 21163 step 128 as rPart4_s4

r3SideRPart pt 22633 22660 1 24 63 false 13 8 32 20 22651 1 from 21163 to 21763 step 128 as rPart4_s5

r3SideRPart pt 22633 22660 1 24 63 false 13 8 32 20 22651 1 from 21763 to 22363 step 128 as rPart4_s6

r3SideRPart pt 22633 22660 1 24 63 false 13 8 32 20 22651 1 from 22363 to 22632 step 128 as rPart4_s7

theorem rPart4 : CertSideR3 pt 22633 22660 1 24 63 false 13 8 32 20 22651 1 18763 22632 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) rPart4_s7))

end Collatz.RiseCapsR3.Cap22633.T019
