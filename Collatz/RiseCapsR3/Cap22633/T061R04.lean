import Collatz.RiseCapsR3.Cap22633.T061Tab
import Collatz.RiseCapsR3.Cap22633.T060R05

namespace Collatz.RiseCapsR3.Cap22633.T061
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 835 to 847 step 5 as rPart4_s1

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 847 to 859 step 5 as rPart4_s2

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 859 to 871 step 5 as rPart4_s3

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 871 to 883 step 5 as rPart4_s4

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 883 to 895 step 5 as rPart4_s5

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 895 to 907 step 5 as rPart4_s6

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 907 to 919 step 5 as rPart4_s7

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 919 to 931 step 5 as rPart4_s8

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 931 to 943 step 5 as rPart4_s9

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 943 to 955 step 5 as rPart4_s10

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 955 to 967 step 5 as rPart4_s11

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 967 to 979 step 5 as rPart4_s12

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 979 to 991 step 5 as rPart4_s13

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 991 to 1003 step 5 as rPart4_s14

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 1003 to 1015 step 5 as rPart4_s15

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 1015 to 1027 step 5 as rPart4_s16

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 1027 to 1039 step 5 as rPart4_s17

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 1039 to 1051 step 5 as rPart4_s18

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 1051 to 1063 step 5 as rPart4_s19

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 1063 to 1075 step 5 as rPart4_s20

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 1075 to 1087 step 5 as rPart4_s21

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 from 1087 to 1088 step 5 as rPart4_s22

theorem rPart4 : CertSideR3 pt 22633 22660 3840 1792 3839 false 3544 2074 34 19 9810 9 835 1088 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)) (CertSideR3.join rPart4_s21 rPart4_s22)))

end Collatz.RiseCapsR3.Cap22633.T061
