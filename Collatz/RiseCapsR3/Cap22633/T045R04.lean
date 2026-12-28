import Collatz.RiseCapsR3.Cap22633.T045Tab

namespace Collatz.RiseCapsR3.Cap22633.T045
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1065 to 1083 step 5 as rPart4_s1

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1083 to 1101 step 5 as rPart4_s2

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1101 to 1119 step 5 as rPart4_s3

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1119 to 1137 step 5 as rPart4_s4

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1137 to 1155 step 5 as rPart4_s5

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1155 to 1173 step 5 as rPart4_s6

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1173 to 1191 step 5 as rPart4_s7

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1191 to 1209 step 5 as rPart4_s8

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1209 to 1227 step 5 as rPart4_s9

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1227 to 1245 step 5 as rPart4_s10

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1245 to 1263 step 5 as rPart4_s11

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1263 to 1281 step 5 as rPart4_s12

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1281 to 1299 step 5 as rPart4_s13

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1299 to 1317 step 5 as rPart4_s14

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1317 to 1335 step 5 as rPart4_s15

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1335 to 1353 step 5 as rPart4_s16

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1353 to 1371 step 5 as rPart4_s17

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1371 to 1389 step 5 as rPart4_s18

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1389 to 1407 step 5 as rPart4_s19

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 from 1407 to 1420 step 5 as rPart4_s20

theorem rPart4 : CertSideR3 pt 22633 22660 384 384 1791 false 478 280 34 11155 22268 6 1065 1420 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)))

end Collatz.RiseCapsR3.Cap22633.T045
