import Collatz.RiseCapsR3.Cap22633.T045Tab
import Collatz.RiseCapsR3.Cap22633.T044R03

namespace Collatz.RiseCapsR3.Cap22633.T045
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 710 to 728 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 728 to 746 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 746 to 764 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 764 to 782 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 782 to 800 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 800 to 818 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 818 to 836 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 836 to 854 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 854 to 872 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 872 to 890 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 890 to 908 step 8 as rPart3_s11

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 908 to 926 step 8 as rPart3_s12

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 926 to 944 step 8 as rPart3_s13

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 944 to 962 step 8 as rPart3_s14

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 962 to 980 step 8 as rPart3_s15

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 980 to 998 step 8 as rPart3_s16

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 998 to 1016 step 8 as rPart3_s17

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1016 to 1034 step 8 as rPart3_s18

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1034 to 1052 step 8 as rPart3_s19

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1052 to 1065 step 8 as rPart3_s20

theorem rPart3 : CertSideR3 pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 710 1065 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)))

end Collatz.RiseCapsR3.Cap22633.T045
