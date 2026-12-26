import Collatz.RiseCapsR3.Cap14197.T031Tab
import Collatz.RiseCapsR3.Cap14197.T030R03

namespace Collatz.RiseCapsR3.Cap14197.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 420 to 425 step 2 as rPart3_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 425 to 430 step 2 as rPart3_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 430 to 435 step 2 as rPart3_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 435 to 440 step 2 as rPart3_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 440 to 445 step 2 as rPart3_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 445 to 450 step 2 as rPart3_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 450 to 455 step 2 as rPart3_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 455 to 460 step 2 as rPart3_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 460 to 465 step 2 as rPart3_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 465 to 470 step 2 as rPart3_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 470 to 475 step 1 as rPart3_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 475 to 479 step 1 as rPart3_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 479 to 483 step 1 as rPart3_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 483 to 487 step 1 as rPart3_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 487 to 491 step 1 as rPart3_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 491 to 495 step 1 as rPart3_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 495 to 499 step 1 as rPart3_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 499 to 503 step 1 as rPart3_s18

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 503 to 507 step 1 as rPart3_s19

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 507 to 511 step 1 as rPart3_s20

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 511 to 514 step 1 as rPart3_s21

theorem rPart3 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 420 514 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) rPart3_s21))

end Collatz.RiseCapsR3.Cap14197.T031
