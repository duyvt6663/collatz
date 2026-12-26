import Collatz.RiseCapsR3.Cap22633.T055Tab
import Collatz.RiseCapsR3.Cap22633.T054R04

namespace Collatz.RiseCapsR3.Cap22633.T055
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 573 to 591 step 8 as rPart4_s1

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 591 to 609 step 8 as rPart4_s2

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 609 to 627 step 8 as rPart4_s3

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 627 to 645 step 8 as rPart4_s4

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 645 to 663 step 8 as rPart4_s5

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 663 to 681 step 8 as rPart4_s6

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 681 to 699 step 8 as rPart4_s7

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 699 to 717 step 8 as rPart4_s8

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 717 to 735 step 8 as rPart4_s9

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 735 to 753 step 8 as rPart4_s10

r3SideRPart pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 from 753 to 761 step 8 as rPart4_s11

theorem rPart4 : CertSideR3 pt 22633 22660 6912 384 1791 false 4598 2690 34 11939 15740 5 573 761 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) rPart4_s11))

end Collatz.RiseCapsR3.Cap22633.T055
