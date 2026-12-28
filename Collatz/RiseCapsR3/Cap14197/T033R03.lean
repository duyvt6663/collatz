import Collatz.RiseCapsR3.Cap14197.T033Tab
import Collatz.RiseCapsR3.Cap14197.T032R05

namespace Collatz.RiseCapsR3.Cap14197.T033
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 392 to 397 step 2 as rPart3_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 397 to 402 step 2 as rPart3_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 402 to 407 step 2 as rPart3_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 407 to 412 step 2 as rPart3_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 412 to 417 step 2 as rPart3_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 417 to 422 step 1 as rPart3_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 422 to 426 step 1 as rPart3_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 426 to 430 step 1 as rPart3_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 430 to 434 step 1 as rPart3_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 434 to 438 step 1 as rPart3_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 438 to 442 step 1 as rPart3_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 442 to 446 step 1 as rPart3_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 446 to 450 step 1 as rPart3_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 450 to 454 step 1 as rPart3_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 454 to 458 step 1 as rPart3_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 458 to 462 step 1 as rPart3_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 462 to 466 step 1 as rPart3_s17

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 466 to 470 step 1 as rPart3_s18

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 470 to 474 step 1 as rPart3_s19

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 474 to 478 step 1 as rPart3_s20

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 478 to 480 step 1 as rPart3_s21

theorem rPart3 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 392 480 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)) rPart3_s21))

end Collatz.RiseCapsR3.Cap14197.T033
