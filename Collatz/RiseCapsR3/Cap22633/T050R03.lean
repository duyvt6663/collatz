import Collatz.RiseCapsR3.Cap22633.T050Tab
import Collatz.RiseCapsR3.Cap22633.T049R06

namespace Collatz.RiseCapsR3.Cap22633.T050
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 721 to 739 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 739 to 757 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 757 to 775 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 775 to 793 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 793 to 811 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 811 to 829 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 829 to 847 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 847 to 865 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 865 to 883 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 883 to 901 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 901 to 919 step 8 as rPart3_s11

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 919 to 937 step 8 as rPart3_s12

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 937 to 955 step 8 as rPart3_s13

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 955 to 973 step 8 as rPart3_s14

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 973 to 991 step 8 as rPart3_s15

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 991 to 1009 step 8 as rPart3_s16

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1009 to 1027 step 8 as rPart3_s17

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1027 to 1045 step 8 as rPart3_s18

r3SideRPart pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 from 1045 to 1049 step 8 as rPart3_s19

theorem rPart3 : CertSideR3 pt 22633 22660 3840 384 1791 false 2658 1555 34 19 9650 7 721 1049 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) rPart3_s19))

end Collatz.RiseCapsR3.Cap22633.T050
