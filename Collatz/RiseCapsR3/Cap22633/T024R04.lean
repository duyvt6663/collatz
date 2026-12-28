import Collatz.RiseCapsR3.Cap22633.T024Tab

namespace Collatz.RiseCapsR3.Cap22633.T024
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 24 63 false 576 337 34 22 21756 1 from 18763 to 19363 step 128 as rPart4_s1

r3SideRPart pt 22633 22660 896 24 63 false 576 337 34 22 21756 1 from 19363 to 19963 step 128 as rPart4_s2

r3SideRPart pt 22633 22660 896 24 63 false 576 337 34 22 21756 1 from 19963 to 20563 step 128 as rPart4_s3

r3SideRPart pt 22633 22660 896 24 63 false 576 337 34 22 21756 1 from 20563 to 21163 step 128 as rPart4_s4

r3SideRPart pt 22633 22660 896 24 63 false 576 337 34 22 21756 1 from 21163 to 21735 step 128 as rPart4_s5

theorem rPart4 : CertSideR3 pt 22633 22660 896 24 63 false 576 337 34 22 21756 1 18763 21735 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) rPart4_s5)

end Collatz.RiseCapsR3.Cap22633.T024
