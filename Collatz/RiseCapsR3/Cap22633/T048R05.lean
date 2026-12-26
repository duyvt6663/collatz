import Collatz.RiseCapsR3.Cap22633.T048Tab
import Collatz.RiseCapsR3.Cap22633.T048R02

namespace Collatz.RiseCapsR3.Cap22633.T048
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1734 to 1752 step 8 as rPart5_s1

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1752 to 1770 step 8 as rPart5_s2

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1770 to 1788 step 8 as rPart5_s3

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1788 to 1806 step 8 as rPart5_s4

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1806 to 1824 step 8 as rPart5_s5

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1824 to 1842 step 8 as rPart5_s6

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1842 to 1860 step 8 as rPart5_s7

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1860 to 1878 step 8 as rPart5_s8

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1878 to 1896 step 8 as rPart5_s9

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1896 to 1914 step 8 as rPart5_s10

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1914 to 1932 step 8 as rPart5_s11

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1932 to 1950 step 8 as rPart5_s12

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1950 to 1968 step 8 as rPart5_s13

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1968 to 1986 step 8 as rPart5_s14

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 1986 to 2004 step 8 as rPart5_s15

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 2004 to 2022 step 8 as rPart5_s16

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 2022 to 2040 step 8 as rPart5_s17

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 2040 to 2058 step 8 as rPart5_s18

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 2058 to 2076 step 8 as rPart5_s19

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 2076 to 2094 step 8 as rPart5_s20

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 2094 to 2112 step 8 as rPart5_s21

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 2112 to 2130 step 8 as rPart5_s22

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 2130 to 2144 step 8 as rPart5_s23

theorem rPart5 : CertSideR3 pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 1734 2144 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s17 rPart5_s18) (CertSideR3.join rPart5_s19 rPart5_s20)) (CertSideR3.join (CertSideR3.join rPart5_s21 rPart5_s22) rPart5_s23)))

end Collatz.RiseCapsR3.Cap22633.T048
