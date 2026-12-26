import Collatz.RiseCapsR3.Cap22633.T067Tab
import Collatz.RiseCapsR3.Cap22633.T067R06

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 378 to 382 step 1 as rPart9_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 382 to 386 step 1 as rPart9_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 386 to 390 step 1 as rPart9_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 390 to 394 step 1 as rPart9_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 394 to 398 step 1 as rPart9_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 398 to 402 step 1 as rPart9_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 402 to 406 step 1 as rPart9_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 406 to 410 step 1 as rPart9_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 410 to 414 step 1 as rPart9_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 414 to 418 step 1 as rPart9_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 418 to 422 step 1 as rPart9_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 422 to 426 step 1 as rPart9_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 426 to 430 step 1 as rPart9_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 430 to 434 step 1 as rPart9_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 434 to 435 step 1 as rPart9_s15

theorem rPart9 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 378 435 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart9_s1 rPart9_s2) (CertSideR3.join rPart9_s3 rPart9_s4)) (CertSideR3.join (CertSideR3.join rPart9_s5 rPart9_s6) (CertSideR3.join rPart9_s7 rPart9_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart9_s9 rPart9_s10) (CertSideR3.join rPart9_s11 rPart9_s12)) (CertSideR3.join (CertSideR3.join rPart9_s13 rPart9_s14) rPart9_s15)))

end Collatz.RiseCapsR3.Cap22633.T067
