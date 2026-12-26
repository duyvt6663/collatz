import Collatz.RiseCapsR3.Cap22633.T069Tab
import Collatz.RiseCapsR3.Cap22633.T069R03

namespace Collatz.RiseCapsR3.Cap22633.T069
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 397 to 401 step 1 as rPart8_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 401 to 406 step 2 as rPart8_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 406 to 411 step 2 as rPart8_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 411 to 416 step 2 as rPart8_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 416 to 421 step 2 as rPart8_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 421 to 426 step 2 as rPart8_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 426 to 431 step 2 as rPart8_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 431 to 436 step 2 as rPart8_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 436 to 441 step 2 as rPart8_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 441 to 446 step 2 as rPart8_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 446 to 451 step 2 as rPart8_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 451 to 456 step 2 as rPart8_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 456 to 461 step 2 as rPart8_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 461 to 466 step 2 as rPart8_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 466 to 471 step 2 as rPart8_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 471 to 476 step 2 as rPart8_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 476 to 479 step 2 as rPart8_s17

theorem rPart8 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 397 479 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s1 rPart8_s2) (CertSideR3.join rPart8_s3 rPart8_s4)) (CertSideR3.join (CertSideR3.join rPart8_s5 rPart8_s6) (CertSideR3.join rPart8_s7 rPart8_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s9 rPart8_s10) (CertSideR3.join rPart8_s11 rPart8_s12)) (CertSideR3.join (CertSideR3.join rPart8_s13 rPart8_s14) (CertSideR3.join rPart8_s15 rPart8_s16)))) rPart8_s17)

end Collatz.RiseCapsR3.Cap22633.T069
