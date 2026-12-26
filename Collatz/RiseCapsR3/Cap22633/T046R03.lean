import Collatz.RiseCapsR3.Cap22633.T046Tab
import Collatz.RiseCapsR3.Cap22633.T045R04

namespace Collatz.RiseCapsR3.Cap22633.T046
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 967 to 985 step 8 as rPart3_s1

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 985 to 1003 step 8 as rPart3_s2

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1003 to 1021 step 8 as rPart3_s3

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1021 to 1039 step 8 as rPart3_s4

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1039 to 1057 step 8 as rPart3_s5

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1057 to 1075 step 8 as rPart3_s6

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1075 to 1093 step 8 as rPart3_s7

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1093 to 1111 step 8 as rPart3_s8

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1111 to 1129 step 8 as rPart3_s9

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1129 to 1147 step 8 as rPart3_s10

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1147 to 1165 step 8 as rPart3_s11

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1165 to 1183 step 8 as rPart3_s12

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1183 to 1201 step 8 as rPart3_s13

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1201 to 1219 step 8 as rPart3_s14

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1219 to 1237 step 8 as rPart3_s15

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1237 to 1255 step 8 as rPart3_s16

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1255 to 1273 step 8 as rPart3_s17

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1273 to 1291 step 8 as rPart3_s18

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1291 to 1309 step 8 as rPart3_s19

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1309 to 1327 step 8 as rPart3_s20

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1327 to 1345 step 8 as rPart3_s21

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1345 to 1363 step 8 as rPart3_s22

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1363 to 1381 step 8 as rPart3_s23

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1381 to 1399 step 8 as rPart3_s24

r3SideRPart pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 from 1399 to 1413 step 8 as rPart3_s25

theorem rPart3 : CertSideR3 pt 22633 22660 896 384 1791 false 802 470 34 19 11154 6 967 1413 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) (CertSideR3.join (CertSideR3.join rPart3_s21 rPart3_s22) (CertSideR3.join rPart3_s23 rPart3_s24))) rPart3_s25))

end Collatz.RiseCapsR3.Cap22633.T046
