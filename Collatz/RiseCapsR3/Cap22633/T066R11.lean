import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R09

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 510 to 513 step 1 as rPart11_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 513 to 516 step 1 as rPart11_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 516 to 519 step 1 as rPart11_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 519 to 522 step 1 as rPart11_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 522 to 525 step 1 as rPart11_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 525 to 528 step 1 as rPart11_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 528 to 531 step 1 as rPart11_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 531 to 534 step 1 as rPart11_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 534 to 537 step 1 as rPart11_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 537 to 540 step 1 as rPart11_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 540 to 543 step 1 as rPart11_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 543 to 546 step 1 as rPart11_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 546 to 549 step 1 as rPart11_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 549 to 552 step 1 as rPart11_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 552 to 555 step 1 as rPart11_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 555 to 558 step 1 as rPart11_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 558 to 561 step 1 as rPart11_s17

theorem rPart11 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 510 561 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart11_s1 rPart11_s2) (CertSideR3.join rPart11_s3 rPart11_s4)) (CertSideR3.join (CertSideR3.join rPart11_s5 rPart11_s6) (CertSideR3.join rPart11_s7 rPart11_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart11_s9 rPart11_s10) (CertSideR3.join rPart11_s11 rPart11_s12)) (CertSideR3.join (CertSideR3.join rPart11_s13 rPart11_s14) (CertSideR3.join rPart11_s15 rPart11_s16)))) rPart11_s17)

end Collatz.RiseCapsR3.Cap22633.T066
