import Collatz.RiseCapsR3.Cap14197.T032Tab
import Collatz.RiseCapsR3.Cap14197.T032R02

namespace Collatz.RiseCapsR3.Cap14197.T032
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 422 to 429 step 1 as rPart6_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 429 to 436 step 1 as rPart6_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 436 to 443 step 1 as rPart6_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 443 to 450 step 1 as rPart6_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 450 to 457 step 1 as rPart6_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 457 to 464 step 1 as rPart6_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 464 to 471 step 1 as rPart6_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 471 to 479 step 1 as rPart6_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 479 to 487 step 1 as rPart6_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 487 to 495 step 1 as rPart6_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 495 to 503 step 1 as rPart6_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 503 to 511 step 1 as rPart6_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 511 to 519 step 1 as rPart6_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 519 to 527 step 1 as rPart6_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 527 to 536 step 2 as rPart6_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 536 to 545 step 2 as rPart6_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 545 to 554 step 2 as rPart6_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 554 to 563 step 2 as rPart6_s18

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 563 to 565 step 2 as rPart6_s19

theorem rPart6 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 422 565 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) (CertSideR3.join (CertSideR3.join rPart6_s17 rPart6_s18) rPart6_s19))

end Collatz.RiseCapsR3.Cap14197.T032
