import Collatz.RiseCapsR3.Cap14197.T033Tab
import Collatz.RiseCapsR3.Cap14197.T032R06

namespace Collatz.RiseCapsR3.Cap14197.T033
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 480 to 484 step 1 as rPart4_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 484 to 488 step 1 as rPart4_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 488 to 492 step 1 as rPart4_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 492 to 496 step 1 as rPart4_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 496 to 500 step 1 as rPart4_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 500 to 504 step 1 as rPart4_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 504 to 508 step 1 as rPart4_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 508 to 512 step 1 as rPart4_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 512 to 516 step 1 as rPart4_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 516 to 520 step 1 as rPart4_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 520 to 524 step 1 as rPart4_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 524 to 528 step 1 as rPart4_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 528 to 532 step 1 as rPart4_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 532 to 536 step 1 as rPart4_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 536 to 540 step 1 as rPart4_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 540 to 544 step 1 as rPart4_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 544 to 548 step 1 as rPart4_s17

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 548 to 552 step 1 as rPart4_s18

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 552 to 554 step 1 as rPart4_s19

theorem rPart4 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 480 554 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) rPart4_s19))

end Collatz.RiseCapsR3.Cap14197.T033
