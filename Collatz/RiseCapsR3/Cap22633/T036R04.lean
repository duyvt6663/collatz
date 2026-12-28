import Collatz.RiseCapsR3.Cap22633.T036Tab

namespace Collatz.RiseCapsR3.Cap22633.T036
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2700 to 2775 step 24 as rPart4_s1

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2775 to 2850 step 24 as rPart4_s2

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2850 to 2925 step 24 as rPart4_s3

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2925 to 3000 step 24 as rPart4_s4

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 3000 to 3075 step 24 as rPart4_s5

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 3075 to 3150 step 24 as rPart4_s6

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 3150 to 3225 step 24 as rPart4_s7

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 3225 to 3300 step 24 as rPart4_s8

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 3300 to 3375 step 24 as rPart4_s9

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 3375 to 3450 step 24 as rPart4_s10

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 3450 to 3525 step 24 as rPart4_s11

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 3525 to 3597 step 24 as rPart4_s12

theorem rPart4 : CertSideR3 pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 2700 3597 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)))

end Collatz.RiseCapsR3.Cap22633.T036
