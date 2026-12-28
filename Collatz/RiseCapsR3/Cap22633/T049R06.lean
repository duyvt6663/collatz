import Collatz.RiseCapsR3.Cap22633.T049Tab
import Collatz.RiseCapsR3.Cap22633.T049R02

namespace Collatz.RiseCapsR3.Cap22633.T049
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1690 to 1708 step 5 as rPart6_s1

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1708 to 1726 step 5 as rPart6_s2

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1726 to 1744 step 5 as rPart6_s3

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1744 to 1762 step 5 as rPart6_s4

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1762 to 1780 step 5 as rPart6_s5

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1780 to 1798 step 5 as rPart6_s6

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1798 to 1816 step 5 as rPart6_s7

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1816 to 1834 step 5 as rPart6_s8

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1834 to 1852 step 5 as rPart6_s9

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1852 to 1870 step 5 as rPart6_s10

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1870 to 1888 step 5 as rPart6_s11

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1888 to 1906 step 5 as rPart6_s12

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1906 to 1924 step 5 as rPart6_s13

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1924 to 1942 step 5 as rPart6_s14

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1942 to 1960 step 5 as rPart6_s15

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1960 to 1978 step 5 as rPart6_s16

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1978 to 1996 step 5 as rPart6_s17

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 1996 to 2014 step 5 as rPart6_s18

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 from 2014 to 2025 step 5 as rPart6_s19

theorem rPart6 : CertSideR3 pt 22633 22660 1792 384 1791 false 1368 801 34 10739 20860 5 1690 2025 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join (CertSideR3.join rPart6_s17 rPart6_s18) rPart6_s19))

end Collatz.RiseCapsR3.Cap22633.T049
