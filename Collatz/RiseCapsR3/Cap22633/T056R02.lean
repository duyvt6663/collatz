import Collatz.RiseCapsR3.Cap22633.T056Tab
import Collatz.RiseCapsR3.Cap22633.T055R02

namespace Collatz.RiseCapsR3.Cap22633.T056
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 462 to 474 step 5 as rPart2_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 474 to 486 step 5 as rPart2_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 486 to 498 step 5 as rPart2_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 498 to 510 step 5 as rPart2_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 510 to 522 step 5 as rPart2_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 522 to 534 step 5 as rPart2_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 534 to 546 step 5 as rPart2_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 546 to 558 step 5 as rPart2_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 558 to 570 step 5 as rPart2_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 570 to 582 step 5 as rPart2_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 582 to 594 step 5 as rPart2_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 594 to 606 step 5 as rPart2_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 606 to 618 step 5 as rPart2_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 618 to 630 step 5 as rPart2_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 630 to 642 step 5 as rPart2_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 642 to 654 step 5 as rPart2_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 654 to 666 step 5 as rPart2_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 666 to 678 step 5 as rPart2_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 678 to 690 step 5 as rPart2_s19

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 690 to 702 step 5 as rPart2_s20

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 702 to 714 step 5 as rPart2_s21

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 714 to 726 step 5 as rPart2_s22

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 726 to 738 step 5 as rPart2_s23

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 738 to 750 step 5 as rPart2_s24

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 750 to 762 step 5 as rPart2_s25

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 762 to 774 step 5 as rPart2_s26

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 774 to 786 step 5 as rPart2_s27

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 786 to 794 step 5 as rPart2_s28

theorem rPart2 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 462 794 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) (CertSideR3.join (CertSideR3.join rPart2_s21 rPart2_s22) (CertSideR3.join rPart2_s23 rPart2_s24))) (CertSideR3.join (CertSideR3.join rPart2_s25 rPart2_s26) (CertSideR3.join rPart2_s27 rPart2_s28))))

end Collatz.RiseCapsR3.Cap22633.T056
