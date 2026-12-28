import Collatz.RiseCapsR3.Cap22633.T067Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T067R04

namespace Collatz.RiseCapsR3.Cap22633.T067
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 435 to 439 step 1 as rPart10_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 439 to 443 step 1 as rPart10_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 443 to 447 step 1 as rPart10_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 447 to 451 step 1 as rPart10_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 451 to 455 step 1 as rPart10_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 455 to 459 step 1 as rPart10_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 459 to 463 step 1 as rPart10_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 463 to 467 step 1 as rPart10_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 467 to 472 step 1 as rPart10_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 472 to 477 step 1 as rPart10_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 477 to 482 step 1 as rPart10_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 482 to 487 step 1 as rPart10_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 487 to 492 step 1 as rPart10_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 from 492 to 495 step 1 as rPart10_s14

theorem rPart10 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 11449 22651 6 435 495 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart10_s1 rPart10_s2) (CertSideR3.join rPart10_s3 rPart10_s4)) (CertSideR3.join (CertSideR3.join rPart10_s5 rPart10_s6) (CertSideR3.join rPart10_s7 rPart10_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart10_s9 rPart10_s10) (CertSideR3.join rPart10_s11 rPart10_s12)) (CertSideR3.join rPart10_s13 rPart10_s14)))

end Collatz.RiseCapsR3.Cap22633.T067
