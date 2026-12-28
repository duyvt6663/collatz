import Collatz.RiseCapsR3.Cap22633.T059Tab
import Collatz.RiseCapsR3.Cap22633.T058R06

namespace Collatz.RiseCapsR3.Cap22633.T059
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 714 to 726 step 5 as rPart3_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 726 to 738 step 5 as rPart3_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 738 to 750 step 5 as rPart3_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 750 to 762 step 5 as rPart3_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 762 to 774 step 5 as rPart3_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 774 to 786 step 5 as rPart3_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 786 to 798 step 5 as rPart3_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 798 to 810 step 5 as rPart3_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 810 to 822 step 5 as rPart3_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 822 to 834 step 5 as rPart3_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 834 to 846 step 5 as rPart3_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 846 to 858 step 5 as rPart3_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 858 to 870 step 5 as rPart3_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 870 to 882 step 5 as rPart3_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 882 to 894 step 5 as rPart3_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 894 to 906 step 5 as rPart3_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 906 to 918 step 5 as rPart3_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 918 to 930 step 5 as rPart3_s18

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 930 to 942 step 5 as rPart3_s19

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 942 to 954 step 5 as rPart3_s20

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 954 to 966 step 5 as rPart3_s21

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 966 to 978 step 5 as rPart3_s22

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 978 to 990 step 5 as rPart3_s23

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 990 to 1002 step 5 as rPart3_s24

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1002 to 1014 step 5 as rPart3_s25

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1014 to 1026 step 5 as rPart3_s26

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 1026 to 1030 step 5 as rPart3_s27

theorem rPart3 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 714 1030 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) (CertSideR3.join (CertSideR3.join rPart3_s21 rPart3_s22) (CertSideR3.join rPart3_s23 rPart3_s24))) (CertSideR3.join (CertSideR3.join rPart3_s25 rPart3_s26) rPart3_s27)))

end Collatz.RiseCapsR3.Cap22633.T059
