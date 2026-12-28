import Collatz.RiseCapsR3.Cap22633.T016Tab
import Collatz.RiseCapsR3.Cap22633.T015R03

namespace Collatz.RiseCapsR3.Cap22633.T016
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 0 to 1051 step 128 as rPart1_s1

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 1051 to 2095 step 128 as rPart1_s2

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 2095 to 3139 step 128 as rPart1_s3

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 3139 to 4183 step 128 as rPart1_s4

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 4183 to 5227 step 128 as rPart1_s5

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 5227 to 6271 step 128 as rPart1_s6

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 6271 to 7315 step 128 as rPart1_s7

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 7315 to 8359 step 128 as rPart1_s8

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 8359 to 9403 step 128 as rPart1_s9

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 9403 to 10447 step 128 as rPart1_s10

r3SideRPart pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 from 10447 to 10877 step 128 as rPart1_s11

theorem rPart1 : CertSideR3 pt 22633 22660 896 1 23 false 562 329 34 21 21756 1 0 10877 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap22633.T016
