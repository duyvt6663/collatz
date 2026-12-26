import Collatz.RiseCapsR3.Cap22633.T058Tab
import Collatz.RiseCapsR3.Cap22633.T058R01

namespace Collatz.RiseCapsR3.Cap22633.T058
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 876 to 888 step 5 as rPart5_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 888 to 900 step 5 as rPart5_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 900 to 912 step 5 as rPart5_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 912 to 924 step 5 as rPart5_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 924 to 936 step 5 as rPart5_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 936 to 948 step 5 as rPart5_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 948 to 960 step 5 as rPart5_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 960 to 972 step 5 as rPart5_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 972 to 984 step 5 as rPart5_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 984 to 996 step 5 as rPart5_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 996 to 1008 step 5 as rPart5_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1008 to 1020 step 5 as rPart5_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1020 to 1032 step 5 as rPart5_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1032 to 1044 step 5 as rPart5_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1044 to 1056 step 5 as rPart5_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1056 to 1068 step 5 as rPart5_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1068 to 1080 step 5 as rPart5_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1080 to 1092 step 5 as rPart5_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 from 1092 to 1095 step 5 as rPart5_s19

theorem rPart5 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 13944 22651 5 876 1095 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join (CertSideR3.join rPart5_s17 rPart5_s18) rPart5_s19))

end Collatz.RiseCapsR3.Cap22633.T058
