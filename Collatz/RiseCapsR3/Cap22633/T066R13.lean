import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R11

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 612 to 615 step 1 as rPart13_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 615 to 618 step 1 as rPart13_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 618 to 621 step 1 as rPart13_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 621 to 624 step 1 as rPart13_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 624 to 627 step 1 as rPart13_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 627 to 630 step 1 as rPart13_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 630 to 633 step 1 as rPart13_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 633 to 636 step 1 as rPart13_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 636 to 639 step 1 as rPart13_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 639 to 642 step 1 as rPart13_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 642 to 645 step 1 as rPart13_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 645 to 648 step 1 as rPart13_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 648 to 651 step 1 as rPart13_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 651 to 654 step 1 as rPart13_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 654 to 657 step 1 as rPart13_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 657 to 660 step 1 as rPart13_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 660 to 663 step 1 as rPart13_s17

theorem rPart13 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 612 663 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart13_s1 rPart13_s2) (CertSideR3.join rPart13_s3 rPart13_s4)) (CertSideR3.join (CertSideR3.join rPart13_s5 rPart13_s6) (CertSideR3.join rPart13_s7 rPart13_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart13_s9 rPart13_s10) (CertSideR3.join rPart13_s11 rPart13_s12)) (CertSideR3.join (CertSideR3.join rPart13_s13 rPart13_s14) (CertSideR3.join rPart13_s15 rPart13_s16)))) rPart13_s17)

end Collatz.RiseCapsR3.Cap22633.T066
