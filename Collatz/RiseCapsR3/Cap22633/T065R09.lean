import Collatz.RiseCapsR3.Cap22633.T065Tab
import Collatz.RiseCapsR3.Cap22633.T065R05

namespace Collatz.RiseCapsR3.Cap22633.T065
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1008 to 1011 step 1 as rPart9_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1011 to 1014 step 1 as rPart9_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1014 to 1017 step 1 as rPart9_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1017 to 1020 step 1 as rPart9_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1020 to 1023 step 1 as rPart9_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1023 to 1026 step 1 as rPart9_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1026 to 1029 step 1 as rPart9_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1029 to 1032 step 1 as rPart9_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1032 to 1035 step 1 as rPart9_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1035 to 1038 step 1 as rPart9_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1038 to 1041 step 1 as rPart9_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1041 to 1044 step 1 as rPart9_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1044 to 1047 step 1 as rPart9_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1047 to 1050 step 1 as rPart9_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1050 to 1053 step 1 as rPart9_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1053 to 1056 step 1 as rPart9_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1056 to 1059 step 1 as rPart9_s17

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1059 to 1062 step 1 as rPart9_s18

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1062 to 1065 step 1 as rPart9_s19

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1065 to 1068 step 1 as rPart9_s20

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1068 to 1071 step 1 as rPart9_s21

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 1071 to 1074 step 1 as rPart9_s22

theorem rPart9 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 1008 1074 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart9_s1 rPart9_s2) (CertSideR3.join rPart9_s3 rPart9_s4)) (CertSideR3.join (CertSideR3.join rPart9_s5 rPart9_s6) (CertSideR3.join rPart9_s7 rPart9_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart9_s9 rPart9_s10) (CertSideR3.join rPart9_s11 rPart9_s12)) (CertSideR3.join (CertSideR3.join rPart9_s13 rPart9_s14) (CertSideR3.join rPart9_s15 rPart9_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart9_s17 rPart9_s18) (CertSideR3.join rPart9_s19 rPart9_s20)) (CertSideR3.join rPart9_s21 rPart9_s22)))

end Collatz.RiseCapsR3.Cap22633.T065
