import Collatz.RiseCapsR3.Cap22633.T065Tab
import Collatz.RiseCapsR3.Cap22633.T065R04

namespace Collatz.RiseCapsR3.Cap22633.T065
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 942 to 945 step 1 as rPart8_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 945 to 948 step 1 as rPart8_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 948 to 951 step 1 as rPart8_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 951 to 954 step 1 as rPart8_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 954 to 957 step 1 as rPart8_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 957 to 960 step 1 as rPart8_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 960 to 963 step 1 as rPart8_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 963 to 966 step 1 as rPart8_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 966 to 969 step 1 as rPart8_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 969 to 972 step 1 as rPart8_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 972 to 975 step 1 as rPart8_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 975 to 978 step 1 as rPart8_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 978 to 981 step 1 as rPart8_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 981 to 984 step 1 as rPart8_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 984 to 987 step 1 as rPart8_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 987 to 990 step 1 as rPart8_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 990 to 993 step 1 as rPart8_s17

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 993 to 996 step 1 as rPart8_s18

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 996 to 999 step 1 as rPart8_s19

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 999 to 1002 step 1 as rPart8_s20

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1002 to 1005 step 1 as rPart8_s21

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1005 to 1008 step 1 as rPart8_s22

theorem rPart8 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 942 1008 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s1 rPart8_s2) (CertSideR3.join rPart8_s3 rPart8_s4)) (CertSideR3.join (CertSideR3.join rPart8_s5 rPart8_s6) (CertSideR3.join rPart8_s7 rPart8_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s9 rPart8_s10) (CertSideR3.join rPart8_s11 rPart8_s12)) (CertSideR3.join (CertSideR3.join rPart8_s13 rPart8_s14) (CertSideR3.join rPart8_s15 rPart8_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s17 rPart8_s18) (CertSideR3.join rPart8_s19 rPart8_s20)) (CertSideR3.join rPart8_s21 rPart8_s22)))

end Collatz.RiseCapsR3.Cap22633.T065
