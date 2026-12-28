import Collatz.RiseCapsR3.Cap22633.T059Tab
import Collatz.RiseCapsR3.Cap22633.T058R04

namespace Collatz.RiseCapsR3.Cap22633.T059
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 398 to 410 step 5 as rPart2_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 410 to 422 step 5 as rPart2_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 422 to 434 step 5 as rPart2_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 434 to 446 step 5 as rPart2_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 446 to 458 step 5 as rPart2_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 458 to 470 step 5 as rPart2_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 470 to 482 step 5 as rPart2_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 482 to 494 step 5 as rPart2_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 494 to 506 step 5 as rPart2_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 506 to 518 step 5 as rPart2_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 518 to 530 step 5 as rPart2_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 530 to 542 step 5 as rPart2_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 542 to 554 step 5 as rPart2_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 554 to 566 step 5 as rPart2_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 566 to 578 step 5 as rPart2_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 578 to 590 step 5 as rPart2_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 590 to 602 step 5 as rPart2_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 602 to 614 step 5 as rPart2_s18

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 614 to 626 step 5 as rPart2_s19

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 626 to 638 step 5 as rPart2_s20

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 638 to 650 step 5 as rPart2_s21

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 650 to 662 step 5 as rPart2_s22

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 662 to 674 step 5 as rPart2_s23

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 674 to 686 step 5 as rPart2_s24

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 686 to 698 step 5 as rPart2_s25

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 698 to 710 step 5 as rPart2_s26

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 710 to 714 step 5 as rPart2_s27

theorem rPart2 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 398 714 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) (CertSideR3.join (CertSideR3.join rPart2_s21 rPart2_s22) (CertSideR3.join rPart2_s23 rPart2_s24))) (CertSideR3.join (CertSideR3.join rPart2_s25 rPart2_s26) rPart2_s27)))

end Collatz.RiseCapsR3.Cap22633.T059
