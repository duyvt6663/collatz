import Collatz.RiseCapsR3.Cap22633.T043Tab
import Collatz.RiseCapsR3.Cap22633.T043R02

namespace Collatz.RiseCapsR3.Cap22633.T043
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1655 to 1673 step 8 as rPart6_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1673 to 1691 step 8 as rPart6_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1691 to 1709 step 8 as rPart6_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1709 to 1727 step 8 as rPart6_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1727 to 1745 step 8 as rPart6_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1745 to 1763 step 8 as rPart6_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1763 to 1781 step 8 as rPart6_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1781 to 1799 step 8 as rPart6_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1799 to 1817 step 8 as rPart6_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1817 to 1835 step 8 as rPart6_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1835 to 1853 step 8 as rPart6_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1853 to 1871 step 8 as rPart6_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1871 to 1889 step 8 as rPart6_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1889 to 1907 step 8 as rPart6_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1907 to 1925 step 8 as rPart6_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1925 to 1943 step 8 as rPart6_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1943 to 1961 step 8 as rPart6_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1961 to 1979 step 8 as rPart6_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 1979 to 1986 step 8 as rPart6_s19

theorem rPart6 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 1655 1986 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join (CertSideR3.join rPart6_s17 rPart6_s18) rPart6_s19))

end Collatz.RiseCapsR3.Cap22633.T043
