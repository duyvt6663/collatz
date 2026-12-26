import Collatz.RiseCapsR3.Cap22633.T036Tab
import Collatz.RiseCapsR3.Cap22633.T035R02

namespace Collatz.RiseCapsR3.Cap22633.T036
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 900 to 975 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 975 to 1050 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1050 to 1125 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1125 to 1200 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1200 to 1275 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1275 to 1350 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1350 to 1425 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1425 to 1500 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1500 to 1575 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1575 to 1650 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1650 to 1725 step 37 as rPart2_s11

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 from 1725 to 1800 step 37 as rPart2_s12

theorem rPart2 : CertSideR3 pt 22633 22660 896 64 383 false 601 352 34 10966 21756 3 900 1800 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)))

end Collatz.RiseCapsR3.Cap22633.T036
