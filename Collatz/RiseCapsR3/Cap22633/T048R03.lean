import Collatz.RiseCapsR3.Cap22633.T048Tab
import Collatz.RiseCapsR3.Cap22633.T047R04

namespace Collatz.RiseCapsR3.Cap22633.T048
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 912 to 930 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 930 to 948 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 948 to 966 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 966 to 984 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 984 to 1002 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1002 to 1020 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1020 to 1038 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1038 to 1056 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1056 to 1074 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1074 to 1092 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1092 to 1110 step 8 as rPart3_s11

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1110 to 1128 step 8 as rPart3_s12

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1128 to 1146 step 8 as rPart3_s13

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1146 to 1164 step 8 as rPart3_s14

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1164 to 1182 step 8 as rPart3_s15

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1182 to 1200 step 8 as rPart3_s16

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1200 to 1218 step 8 as rPart3_s17

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1218 to 1236 step 8 as rPart3_s18

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1236 to 1254 step 8 as rPart3_s19

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1254 to 1272 step 8 as rPart3_s20

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1272 to 1290 step 8 as rPart3_s21

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1290 to 1308 step 8 as rPart3_s22

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1308 to 1323 step 8 as rPart3_s23

theorem rPart3 : CertSideR3 pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 912 1323 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) (CertSideR3.join (CertSideR3.join rPart3_s21 rPart3_s22) rPart3_s23)))

end Collatz.RiseCapsR3.Cap22633.T048
