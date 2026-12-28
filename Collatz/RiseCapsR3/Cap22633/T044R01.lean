import Collatz.RiseCapsR3.Cap22633.T044Tab
import Collatz.RiseCapsR3.Cap22633.T043R05

namespace Collatz.RiseCapsR3.Cap22633.T044
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 0 to 73 step 17 as rPart1_s1

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 73 to 103 step 12 as rPart1_s2

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 103 to 126 step 10 as rPart1_s3

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 126 to 145 step 8 as rPart1_s4

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 145 to 163 step 8 as rPart1_s5

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 163 to 181 step 8 as rPart1_s6

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 181 to 199 step 8 as rPart1_s7

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 199 to 217 step 8 as rPart1_s8

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 217 to 235 step 8 as rPart1_s9

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 235 to 253 step 8 as rPart1_s10

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 253 to 271 step 8 as rPart1_s11

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 271 to 289 step 8 as rPart1_s12

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 289 to 307 step 8 as rPart1_s13

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 307 to 325 step 8 as rPart1_s14

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 325 to 343 step 8 as rPart1_s15

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 343 to 361 step 8 as rPart1_s16

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 361 to 379 step 8 as rPart1_s17

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 379 to 397 step 8 as rPart1_s18

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 397 to 415 step 8 as rPart1_s19

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 415 to 433 step 8 as rPart1_s20

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 433 to 451 step 8 as rPart1_s21

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 451 to 469 step 8 as rPart1_s22

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 469 to 487 step 8 as rPart1_s23

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 487 to 505 step 8 as rPart1_s24

r3SideRPart pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 from 505 to 521 step 8 as rPart1_s25

theorem rPart1 : CertSideR3 pt 22633 22660 384 384 1791 false 478 280 34 19 11154 6 0 521 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)) (CertSideR3.join (CertSideR3.join rPart1_s21 rPart1_s22) (CertSideR3.join rPart1_s23 rPart1_s24))) rPart1_s25))

end Collatz.RiseCapsR3.Cap22633.T044
