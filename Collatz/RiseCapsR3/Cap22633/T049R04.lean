import Collatz.RiseCapsR3.Cap22633.T049Tab

namespace Collatz.RiseCapsR3.Cap22633.T049
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1014 to 1032 step 8 as rPart4_s1

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1032 to 1050 step 8 as rPart4_s2

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1050 to 1068 step 8 as rPart4_s3

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1068 to 1086 step 8 as rPart4_s4

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1086 to 1104 step 8 as rPart4_s5

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1104 to 1122 step 8 as rPart4_s6

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1122 to 1140 step 8 as rPart4_s7

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1140 to 1158 step 8 as rPart4_s8

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1158 to 1176 step 8 as rPart4_s9

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1176 to 1194 step 8 as rPart4_s10

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1194 to 1212 step 8 as rPart4_s11

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1212 to 1230 step 8 as rPart4_s12

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1230 to 1248 step 8 as rPart4_s13

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1248 to 1266 step 8 as rPart4_s14

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1266 to 1284 step 8 as rPart4_s15

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1284 to 1302 step 8 as rPart4_s16

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1302 to 1320 step 8 as rPart4_s17

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1320 to 1338 step 8 as rPart4_s18

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1338 to 1352 step 8 as rPart4_s19

theorem rPart4 : CertSideR3 pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 1014 1352 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) rPart4_s19))

end Collatz.RiseCapsR3.Cap22633.T049
