import Collatz.RiseCapsR3.Cap22633.T063Tab
import Collatz.RiseCapsR3.Cap22633.T063R03

namespace Collatz.RiseCapsR3.Cap22633.T063
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1512 to 1524 step 3 as rPart7_s1

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1524 to 1536 step 3 as rPart7_s2

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1536 to 1548 step 3 as rPart7_s3

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1548 to 1560 step 3 as rPart7_s4

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1560 to 1572 step 3 as rPart7_s5

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1572 to 1584 step 3 as rPart7_s6

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1584 to 1596 step 3 as rPart7_s7

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1596 to 1608 step 3 as rPart7_s8

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1608 to 1620 step 3 as rPart7_s9

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1620 to 1632 step 3 as rPart7_s10

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1632 to 1644 step 3 as rPart7_s11

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1644 to 1656 step 3 as rPart7_s12

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1656 to 1668 step 3 as rPart7_s13

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1668 to 1680 step 3 as rPart7_s14

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1680 to 1692 step 3 as rPart7_s15

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1692 to 1704 step 3 as rPart7_s16

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1704 to 1716 step 3 as rPart7_s17

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1716 to 1728 step 3 as rPart7_s18

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1728 to 1740 step 3 as rPart7_s19

r3SideRPart pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 from 1740 to 1746 step 3 as rPart7_s20

theorem rPart7 : CertSideR3 pt 22633 22660 6912 1792 3839 false 5479 3206 34 28 15740 9 1512 1746 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s1 rPart7_s2) (CertSideR3.join rPart7_s3 rPart7_s4)) (CertSideR3.join (CertSideR3.join rPart7_s5 rPart7_s6) (CertSideR3.join rPart7_s7 rPart7_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s9 rPart7_s10) (CertSideR3.join rPart7_s11 rPart7_s12)) (CertSideR3.join (CertSideR3.join rPart7_s13 rPart7_s14) (CertSideR3.join rPart7_s15 rPart7_s16)))) (CertSideR3.join (CertSideR3.join rPart7_s17 rPart7_s18) (CertSideR3.join rPart7_s19 rPart7_s20)))

end Collatz.RiseCapsR3.Cap22633.T063
