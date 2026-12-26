import Collatz.RiseCapsR3.Cap22633.T065Tab
import Collatz.RiseCapsR3.Cap22633.T065R03

namespace Collatz.RiseCapsR3.Cap22633.T065
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 872 to 875 step 1 as rPart7_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 875 to 878 step 1 as rPart7_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 878 to 881 step 1 as rPart7_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 881 to 884 step 1 as rPart7_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 884 to 887 step 1 as rPart7_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 887 to 890 step 1 as rPart7_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 890 to 893 step 1 as rPart7_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 893 to 896 step 1 as rPart7_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 896 to 899 step 1 as rPart7_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 899 to 902 step 1 as rPart7_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 902 to 905 step 1 as rPart7_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 905 to 908 step 1 as rPart7_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 908 to 911 step 1 as rPart7_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 911 to 914 step 1 as rPart7_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 914 to 917 step 1 as rPart7_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 917 to 920 step 1 as rPart7_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 920 to 923 step 1 as rPart7_s17

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 923 to 926 step 1 as rPart7_s18

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 926 to 929 step 1 as rPart7_s19

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 929 to 932 step 1 as rPart7_s20

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 932 to 935 step 1 as rPart7_s21

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 935 to 938 step 1 as rPart7_s22

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 938 to 941 step 1 as rPart7_s23

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 from 941 to 942 step 1 as rPart7_s24

theorem rPart7 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 25 7224 6 872 942 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s1 rPart7_s2) (CertSideR3.join rPart7_s3 rPart7_s4)) (CertSideR3.join (CertSideR3.join rPart7_s5 rPart7_s6) (CertSideR3.join rPart7_s7 rPart7_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s9 rPart7_s10) (CertSideR3.join rPart7_s11 rPart7_s12)) (CertSideR3.join (CertSideR3.join rPart7_s13 rPart7_s14) (CertSideR3.join rPart7_s15 rPart7_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s17 rPart7_s18) (CertSideR3.join rPart7_s19 rPart7_s20)) (CertSideR3.join (CertSideR3.join rPart7_s21 rPart7_s22) (CertSideR3.join rPart7_s23 rPart7_s24))))

end Collatz.RiseCapsR3.Cap22633.T065
