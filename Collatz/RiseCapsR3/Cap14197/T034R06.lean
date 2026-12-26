import Collatz.RiseCapsR3.Cap14197.T034Tab
import Collatz.RiseCapsR3.Cap14197.T034R04

namespace Collatz.RiseCapsR3.Cap14197.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 377 to 383 step 2 as rPart6_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 383 to 389 step 2 as rPart6_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 389 to 396 step 2 as rPart6_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 396 to 403 step 3 as rPart6_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 403 to 410 step 3 as rPart6_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 410 to 417 step 3 as rPart6_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 417 to 424 step 3 as rPart6_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 424 to 431 step 3 as rPart6_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 431 to 438 step 3 as rPart6_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 438 to 445 step 3 as rPart6_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 445 to 452 step 3 as rPart6_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 452 to 460 step 3 as rPart6_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 460 to 468 step 3 as rPart6_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 468 to 476 step 3 as rPart6_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 476 to 484 step 3 as rPart6_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 484 to 492 step 3 as rPart6_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 492 to 499 step 3 as rPart6_s17

theorem rPart6 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 377 499 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) rPart6_s17)

end Collatz.RiseCapsR3.Cap14197.T034
