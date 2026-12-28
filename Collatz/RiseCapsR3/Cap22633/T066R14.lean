import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R12

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 663 to 666 step 1 as rPart14_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 666 to 669 step 1 as rPart14_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 669 to 672 step 1 as rPart14_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 672 to 675 step 1 as rPart14_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 675 to 678 step 1 as rPart14_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 678 to 681 step 1 as rPart14_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 681 to 684 step 1 as rPart14_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 684 to 687 step 1 as rPart14_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 687 to 690 step 1 as rPart14_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 690 to 693 step 1 as rPart14_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 693 to 696 step 1 as rPart14_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 696 to 699 step 1 as rPart14_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 699 to 702 step 1 as rPart14_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 702 to 704 step 1 as rPart14_s14

theorem rPart14 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 663 704 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart14_s1 rPart14_s2) (CertSideR3.join rPart14_s3 rPart14_s4)) (CertSideR3.join (CertSideR3.join rPart14_s5 rPart14_s6) (CertSideR3.join rPart14_s7 rPart14_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart14_s9 rPart14_s10) (CertSideR3.join rPart14_s11 rPart14_s12)) (CertSideR3.join rPart14_s13 rPart14_s14)))

end Collatz.RiseCapsR3.Cap22633.T066
