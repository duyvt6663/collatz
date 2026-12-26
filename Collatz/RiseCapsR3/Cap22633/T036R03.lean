import Collatz.RiseCapsR3.Cap22633.T036Tab
import Collatz.RiseCapsR3.Cap22633.T035R03

namespace Collatz.RiseCapsR3.Cap22633.T036
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1800 to 1875 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1875 to 1950 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1950 to 2025 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2025 to 2100 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2100 to 2175 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2175 to 2250 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2250 to 2325 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2325 to 2400 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2400 to 2475 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2475 to 2550 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2550 to 2625 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 2625 to 2700 step 37 as rPart3_s12

theorem rPart3 : CertSideR3 pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 1800 2700 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)))

end Collatz.RiseCapsR3.Cap22633.T036
