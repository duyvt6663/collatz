import Collatz.RiseCapsR3.Cap22633.T057Tab
import Collatz.RiseCapsR3.Cap22633.T056R02

namespace Collatz.RiseCapsR3.Cap22633.T057
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 266 to 278 step 3 as rPart2_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 278 to 290 step 3 as rPart2_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 290 to 302 step 3 as rPart2_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 302 to 314 step 3 as rPart2_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 314 to 326 step 3 as rPart2_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 326 to 338 step 3 as rPart2_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 338 to 350 step 3 as rPart2_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 350 to 362 step 3 as rPart2_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 362 to 374 step 3 as rPart2_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 374 to 386 step 3 as rPart2_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 386 to 398 step 3 as rPart2_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 398 to 410 step 3 as rPart2_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 410 to 422 step 3 as rPart2_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 422 to 434 step 3 as rPart2_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 434 to 446 step 3 as rPart2_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 446 to 458 step 3 as rPart2_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 458 to 470 step 3 as rPart2_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 470 to 482 step 3 as rPart2_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 482 to 494 step 3 as rPart2_s19

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 494 to 506 step 3 as rPart2_s20

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 506 to 518 step 3 as rPart2_s21

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 518 to 530 step 3 as rPart2_s22

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 from 530 to 532 step 3 as rPart2_s23

theorem rPart2 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 7304 13943 5 266 532 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) (CertSideR3.join (CertSideR3.join rPart2_s21 rPart2_s22) rPart2_s23)))

end Collatz.RiseCapsR3.Cap22633.T057
