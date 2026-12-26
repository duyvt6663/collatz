import Collatz.RiseCapsR3.Cap22633.T057Tab

namespace Collatz.RiseCapsR3.Cap22633.T057
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 798 to 810 step 5 as rPart4_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 810 to 822 step 5 as rPart4_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 822 to 834 step 5 as rPart4_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 834 to 846 step 5 as rPart4_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 846 to 858 step 5 as rPart4_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 858 to 870 step 5 as rPart4_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 870 to 882 step 5 as rPart4_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 882 to 894 step 5 as rPart4_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 894 to 906 step 5 as rPart4_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 906 to 918 step 5 as rPart4_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 918 to 930 step 5 as rPart4_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 930 to 942 step 5 as rPart4_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 942 to 954 step 5 as rPart4_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 954 to 966 step 5 as rPart4_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 966 to 978 step 5 as rPart4_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 978 to 990 step 5 as rPart4_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 990 to 1002 step 5 as rPart4_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1002 to 1014 step 5 as rPart4_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1014 to 1026 step 5 as rPart4_s19

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1026 to 1038 step 5 as rPart4_s20

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1038 to 1050 step 5 as rPart4_s21

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1050 to 1062 step 5 as rPart4_s22

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 1062 to 1064 step 5 as rPart4_s23

theorem rPart4 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 798 1064 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)) (CertSideR3.join (CertSideR3.join rPart4_s21 rPart4_s22) rPart4_s23)))

end Collatz.RiseCapsR3.Cap22633.T057
