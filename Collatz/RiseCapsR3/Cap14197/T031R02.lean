import Collatz.RiseCapsR3.Cap14197.T031Tab
import Collatz.RiseCapsR3.Cap14197.T030R02

namespace Collatz.RiseCapsR3.Cap14197.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 297 to 304 step 3 as rPart2_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 304 to 311 step 3 as rPart2_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 311 to 318 step 2 as rPart2_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 318 to 324 step 2 as rPart2_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 324 to 330 step 2 as rPart2_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 330 to 336 step 2 as rPart2_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 336 to 342 step 2 as rPart2_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 342 to 348 step 2 as rPart2_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 348 to 354 step 2 as rPart2_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 354 to 360 step 2 as rPart2_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 360 to 366 step 2 as rPart2_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 366 to 372 step 2 as rPart2_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 372 to 378 step 2 as rPart2_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 378 to 383 step 2 as rPart2_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 383 to 388 step 2 as rPart2_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 388 to 393 step 2 as rPart2_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 393 to 398 step 2 as rPart2_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 398 to 403 step 2 as rPart2_s18

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 403 to 408 step 2 as rPart2_s19

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 408 to 413 step 2 as rPart2_s20

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 413 to 418 step 2 as rPart2_s21

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 418 to 420 step 2 as rPart2_s22

theorem rPart2 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 297 420 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) (CertSideR3.join rPart2_s21 rPart2_s22)))

end Collatz.RiseCapsR3.Cap14197.T031
