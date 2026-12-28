import Collatz.RiseCapsR3.Cap22633.T048Tab

namespace Collatz.RiseCapsR3.Cap22633.T048
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 0 to 79 step 19 as rPart1_s1

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 79 to 112 step 13 as rPart1_s2

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 112 to 137 step 11 as rPart1_s3

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 137 to 158 step 9 as rPart1_s4

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 158 to 177 step 8 as rPart1_s5

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 177 to 195 step 8 as rPart1_s6

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 195 to 213 step 8 as rPart1_s7

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 213 to 231 step 8 as rPart1_s8

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 231 to 249 step 8 as rPart1_s9

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 249 to 267 step 8 as rPart1_s10

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 267 to 285 step 8 as rPart1_s11

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 285 to 303 step 8 as rPart1_s12

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 303 to 321 step 8 as rPart1_s13

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 321 to 339 step 8 as rPart1_s14

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 339 to 357 step 8 as rPart1_s15

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 357 to 375 step 8 as rPart1_s16

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 375 to 393 step 8 as rPart1_s17

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 393 to 411 step 8 as rPart1_s18

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 411 to 429 step 8 as rPart1_s19

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 429 to 447 step 8 as rPart1_s20

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 447 to 465 step 8 as rPart1_s21

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 465 to 483 step 8 as rPart1_s22

r3SideRPart pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 from 483 to 501 step 8 as rPart1_s23

theorem rPart1 : CertSideR3 pt 22633 22660 1792 384 1791 false 1368 801 34 19 10738 5 0 501 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)) (CertSideR3.join (CertSideR3.join rPart1_s21 rPart1_s22) rPart1_s23)))

end Collatz.RiseCapsR3.Cap22633.T048
