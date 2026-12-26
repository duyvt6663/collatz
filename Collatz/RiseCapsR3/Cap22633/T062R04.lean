import Collatz.RiseCapsR3.Cap22633.T062Tab
import Collatz.RiseCapsR3.Cap22633.T061R02

namespace Collatz.RiseCapsR3.Cap22633.T062
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 753 to 765 step 5 as rPart4_s1

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 765 to 777 step 5 as rPart4_s2

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 777 to 789 step 5 as rPart4_s3

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 789 to 801 step 5 as rPart4_s4

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 801 to 813 step 5 as rPart4_s5

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 813 to 825 step 5 as rPart4_s6

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 825 to 837 step 5 as rPart4_s7

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 837 to 849 step 5 as rPart4_s8

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 849 to 861 step 5 as rPart4_s9

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 861 to 873 step 5 as rPart4_s10

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 873 to 885 step 5 as rPart4_s11

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 885 to 897 step 5 as rPart4_s12

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 897 to 909 step 5 as rPart4_s13

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 909 to 921 step 5 as rPart4_s14

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 921 to 933 step 5 as rPart4_s15

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 933 to 945 step 5 as rPart4_s16

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 945 to 957 step 5 as rPart4_s17

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 957 to 969 step 5 as rPart4_s18

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 969 to 981 step 5 as rPart4_s19

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 981 to 993 step 5 as rPart4_s20

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 993 to 1001 step 5 as rPart4_s21

theorem rPart4 : CertSideR3 pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 753 1001 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)) rPart4_s21))

end Collatz.RiseCapsR3.Cap22633.T062
