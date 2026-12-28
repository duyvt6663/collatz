import Collatz.RiseCapsR3.Cap14197.T029Tab
import Collatz.RiseCapsR3.Cap14197.T028R02

namespace Collatz.RiseCapsR3.Cap14197.T029
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 402 to 420 step 5 as rPart2_s1

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 420 to 438 step 5 as rPart2_s2

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 438 to 456 step 5 as rPart2_s3

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 456 to 474 step 5 as rPart2_s4

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 474 to 492 step 5 as rPart2_s5

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 492 to 510 step 5 as rPart2_s6

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 510 to 528 step 5 as rPart2_s7

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 528 to 546 step 5 as rPart2_s8

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 546 to 564 step 5 as rPart2_s9

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 564 to 582 step 5 as rPart2_s10

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 582 to 600 step 5 as rPart2_s11

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 600 to 618 step 5 as rPart2_s12

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 618 to 636 step 5 as rPart2_s13

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 636 to 654 step 5 as rPart2_s14

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 654 to 672 step 5 as rPart2_s15

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 672 to 690 step 5 as rPart2_s16

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 690 to 708 step 5 as rPart2_s17

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 708 to 726 step 5 as rPart2_s18

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 726 to 744 step 5 as rPart2_s19

r3SideRPart pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 from 744 to 748 step 5 as rPart2_s20

theorem rPart2 : CertSideR3 pt 14197 14227 2688 384 1791 false 1934 1132 34 21 11528 8 402 748 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)))

end Collatz.RiseCapsR3.Cap14197.T029
