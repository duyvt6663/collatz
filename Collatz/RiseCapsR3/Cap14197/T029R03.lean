import Collatz.RiseCapsR3.Cap14197.T029Tab
import Collatz.RiseCapsR3.Cap14197.T028R03

namespace Collatz.RiseCapsR3.Cap14197.T029
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 748 to 766 step 5 as rPart3_s1

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 766 to 784 step 5 as rPart3_s2

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 784 to 802 step 5 as rPart3_s3

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 802 to 820 step 5 as rPart3_s4

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 820 to 838 step 5 as rPart3_s5

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 838 to 856 step 5 as rPart3_s6

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 856 to 874 step 5 as rPart3_s7

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 874 to 892 step 5 as rPart3_s8

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 892 to 910 step 5 as rPart3_s9

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 910 to 928 step 5 as rPart3_s10

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 928 to 946 step 5 as rPart3_s11

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 946 to 964 step 5 as rPart3_s12

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 964 to 982 step 5 as rPart3_s13

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 982 to 1000 step 5 as rPart3_s14

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1000 to 1018 step 5 as rPart3_s15

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1018 to 1036 step 5 as rPart3_s16

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1036 to 1054 step 5 as rPart3_s17

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1054 to 1072 step 5 as rPart3_s18

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1072 to 1090 step 5 as rPart3_s19

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 1090 to 1094 step 5 as rPart3_s20

theorem rPart3 : CertSideR3 pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 748 1094 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)))

end Collatz.RiseCapsR3.Cap14197.T029
