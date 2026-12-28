import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R10

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 561 to 564 step 1 as rPart12_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 564 to 567 step 1 as rPart12_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 567 to 570 step 1 as rPart12_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 570 to 573 step 1 as rPart12_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 573 to 576 step 1 as rPart12_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 576 to 579 step 1 as rPart12_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 579 to 582 step 1 as rPart12_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 582 to 585 step 1 as rPart12_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 585 to 588 step 1 as rPart12_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 588 to 591 step 1 as rPart12_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 591 to 594 step 1 as rPart12_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 594 to 597 step 1 as rPart12_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 597 to 600 step 1 as rPart12_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 600 to 603 step 1 as rPart12_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 603 to 606 step 1 as rPart12_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 606 to 609 step 1 as rPart12_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 609 to 612 step 1 as rPart12_s17

theorem rPart12 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 561 612 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart12_s1 rPart12_s2) (CertSideR3.join rPart12_s3 rPart12_s4)) (CertSideR3.join (CertSideR3.join rPart12_s5 rPart12_s6) (CertSideR3.join rPart12_s7 rPart12_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart12_s9 rPart12_s10) (CertSideR3.join rPart12_s11 rPart12_s12)) (CertSideR3.join (CertSideR3.join rPart12_s13 rPart12_s14) (CertSideR3.join rPart12_s15 rPart12_s16)))) rPart12_s17)

end Collatz.RiseCapsR3.Cap22633.T066
