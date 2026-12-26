import Collatz.RiseCapsR3.Cap22633.T056Tab
import Collatz.RiseCapsR3.Cap22633.T055R03

namespace Collatz.RiseCapsR3.Cap22633.T056
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 794 to 806 step 5 as rPart3_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 806 to 818 step 5 as rPart3_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 818 to 830 step 5 as rPart3_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 830 to 842 step 5 as rPart3_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 842 to 854 step 5 as rPart3_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 854 to 866 step 5 as rPart3_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 866 to 878 step 5 as rPart3_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 878 to 890 step 5 as rPart3_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 890 to 902 step 5 as rPart3_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 902 to 914 step 5 as rPart3_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 914 to 926 step 5 as rPart3_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 926 to 938 step 5 as rPart3_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 938 to 950 step 5 as rPart3_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 950 to 962 step 5 as rPart3_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 962 to 974 step 5 as rPart3_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 974 to 986 step 5 as rPart3_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 986 to 998 step 5 as rPart3_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 998 to 1010 step 5 as rPart3_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1010 to 1022 step 5 as rPart3_s19

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1022 to 1034 step 5 as rPart3_s20

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1034 to 1046 step 5 as rPart3_s21

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1046 to 1058 step 5 as rPart3_s22

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1058 to 1070 step 5 as rPart3_s23

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1070 to 1082 step 5 as rPart3_s24

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1082 to 1094 step 5 as rPart3_s25

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1094 to 1106 step 5 as rPart3_s26

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1106 to 1118 step 5 as rPart3_s27

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 1118 to 1126 step 5 as rPart3_s28

theorem rPart3 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 794 1126 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) (CertSideR3.join (CertSideR3.join rPart3_s21 rPart3_s22) (CertSideR3.join rPart3_s23 rPart3_s24))) (CertSideR3.join (CertSideR3.join rPart3_s25 rPart3_s26) (CertSideR3.join rPart3_s27 rPart3_s28))))

end Collatz.RiseCapsR3.Cap22633.T056
