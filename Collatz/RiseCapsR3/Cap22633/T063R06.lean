import Collatz.RiseCapsR3.Cap22633.T063Tab
import Collatz.RiseCapsR3.Cap22633.T063R02

namespace Collatz.RiseCapsR3.Cap22633.T063
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1272 to 1284 step 5 as rPart6_s1

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1284 to 1296 step 5 as rPart6_s2

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1296 to 1308 step 5 as rPart6_s3

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1308 to 1320 step 5 as rPart6_s4

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1320 to 1332 step 5 as rPart6_s5

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1332 to 1344 step 5 as rPart6_s6

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1344 to 1356 step 5 as rPart6_s7

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1356 to 1368 step 5 as rPart6_s8

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1368 to 1380 step 5 as rPart6_s9

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1380 to 1392 step 5 as rPart6_s10

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1392 to 1404 step 5 as rPart6_s11

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1404 to 1416 step 5 as rPart6_s12

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1416 to 1428 step 5 as rPart6_s13

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1428 to 1440 step 5 as rPart6_s14

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1440 to 1452 step 5 as rPart6_s15

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1452 to 1464 step 5 as rPart6_s16

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1464 to 1476 step 5 as rPart6_s17

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1476 to 1488 step 5 as rPart6_s18

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1488 to 1500 step 5 as rPart6_s19

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1500 to 1512 step 5 as rPart6_s20

theorem rPart6 : CertSideR3 pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 1272 1512 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join (CertSideR3.join rPart6_s17 rPart6_s18) (CertSideR3.join rPart6_s19 rPart6_s20)))

end Collatz.RiseCapsR3.Cap22633.T063
