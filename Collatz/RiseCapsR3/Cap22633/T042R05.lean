import Collatz.RiseCapsR3.Cap22633.T042Tab
import Collatz.RiseCapsR3.Cap22633.T042R01

namespace Collatz.RiseCapsR3.Cap22633.T042
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1896 to 1914 step 8 as rPart5_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1914 to 1932 step 8 as rPart5_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1932 to 1950 step 8 as rPart5_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1950 to 1968 step 8 as rPart5_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1968 to 1986 step 8 as rPart5_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 1986 to 2004 step 8 as rPart5_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2004 to 2022 step 8 as rPart5_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2022 to 2040 step 8 as rPart5_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2040 to 2058 step 8 as rPart5_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2058 to 2076 step 8 as rPart5_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2076 to 2094 step 8 as rPart5_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2094 to 2112 step 8 as rPart5_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2112 to 2130 step 8 as rPart5_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2130 to 2148 step 8 as rPart5_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2148 to 2166 step 8 as rPart5_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2166 to 2184 step 8 as rPart5_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2184 to 2202 step 8 as rPart5_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2202 to 2220 step 8 as rPart5_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2220 to 2238 step 8 as rPart5_s19

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2238 to 2256 step 8 as rPart5_s20

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2256 to 2274 step 8 as rPart5_s21

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2274 to 2292 step 8 as rPart5_s22

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2292 to 2310 step 8 as rPart5_s23

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2310 to 2328 step 8 as rPart5_s24

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 from 2328 to 2342 step 8 as rPart5_s25

theorem rPart5 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 19 11154 4 1896 2342 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s17 rPart5_s18) (CertSideR3.join rPart5_s19 rPart5_s20)) (CertSideR3.join (CertSideR3.join rPart5_s21 rPart5_s22) (CertSideR3.join rPart5_s23 rPart5_s24))) rPart5_s25))

end Collatz.RiseCapsR3.Cap22633.T042
