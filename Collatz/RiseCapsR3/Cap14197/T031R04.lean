import Collatz.RiseCapsR3.Cap14197.T031Tab

namespace Collatz.RiseCapsR3.Cap14197.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 514 to 518 step 1 as rPart4_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 518 to 522 step 1 as rPart4_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 522 to 526 step 1 as rPart4_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 526 to 530 step 1 as rPart4_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 530 to 534 step 1 as rPart4_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 534 to 538 step 1 as rPart4_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 538 to 542 step 1 as rPart4_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 542 to 546 step 1 as rPart4_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 546 to 550 step 1 as rPart4_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 550 to 554 step 1 as rPart4_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 554 to 558 step 1 as rPart4_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 558 to 562 step 1 as rPart4_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 562 to 566 step 1 as rPart4_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 566 to 570 step 1 as rPart4_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 570 to 574 step 1 as rPart4_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 574 to 578 step 1 as rPart4_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 578 to 582 step 1 as rPart4_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 582 to 586 step 1 as rPart4_s18

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 586 to 590 step 1 as rPart4_s19

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 590 to 593 step 1 as rPart4_s20

theorem rPart4 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 514 593 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)))

end Collatz.RiseCapsR3.Cap14197.T031
