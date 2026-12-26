import Collatz.RiseCapsR3.Cap22633.T043Tab
import Collatz.RiseCapsR3.Cap22633.T043R04

namespace Collatz.RiseCapsR3.Cap22633.T043
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2317 to 2335 step 8 as rPart8_s1

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2335 to 2353 step 8 as rPart8_s2

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2353 to 2371 step 8 as rPart8_s3

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2371 to 2389 step 8 as rPart8_s4

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2389 to 2407 step 8 as rPart8_s5

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2407 to 2425 step 8 as rPart8_s6

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2425 to 2443 step 8 as rPart8_s7

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2443 to 2461 step 8 as rPart8_s8

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2461 to 2479 step 8 as rPart8_s9

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2479 to 2498 step 8 as rPart8_s10

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2498 to 2518 step 9 as rPart8_s11

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2518 to 2539 step 10 as rPart8_s12

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2539 to 2562 step 10 as rPart8_s13

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2562 to 2587 step 11 as rPart8_s14

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2587 to 2615 step 13 as rPart8_s15

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2615 to 2648 step 14 as rPart8_s16

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2648 to 2689 step 17 as rPart8_s17

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2689 to 2751 step 23 as rPart8_s18

r3SideRPart pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 from 2751 to 2875 step 45 as rPart8_s19

theorem rPart8 : CertSideR3 pt 22633 22660 1 384 1791 false 238 140 34 11155 22651 4 2317 2875 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s1 rPart8_s2) (CertSideR3.join rPart8_s3 rPart8_s4)) (CertSideR3.join (CertSideR3.join rPart8_s5 rPart8_s6) (CertSideR3.join rPart8_s7 rPart8_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s9 rPart8_s10) (CertSideR3.join rPart8_s11 rPart8_s12)) (CertSideR3.join (CertSideR3.join rPart8_s13 rPart8_s14) (CertSideR3.join rPart8_s15 rPart8_s16)))) (CertSideR3.join (CertSideR3.join rPart8_s17 rPart8_s18) rPart8_s19))

end Collatz.RiseCapsR3.Cap22633.T043
