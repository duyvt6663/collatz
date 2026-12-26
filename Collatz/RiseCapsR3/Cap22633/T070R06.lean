import Collatz.RiseCapsR3.Cap22633.T070Tab
import Collatz.RiseCapsR3.Cap22633.T070R03

namespace Collatz.RiseCapsR3.Cap22633.T070
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 347 to 350 step 1 as rPart6_s1

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 350 to 353 step 1 as rPart6_s2

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 353 to 356 step 1 as rPart6_s3

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 356 to 359 step 1 as rPart6_s4

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 359 to 362 step 1 as rPart6_s5

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 362 to 365 step 1 as rPart6_s6

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 365 to 368 step 1 as rPart6_s7

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 368 to 371 step 1 as rPart6_s8

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 371 to 374 step 1 as rPart6_s9

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 374 to 377 step 1 as rPart6_s10

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 377 to 380 step 1 as rPart6_s11

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 380 to 383 step 1 as rPart6_s12

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 383 to 386 step 1 as rPart6_s13

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 386 to 389 step 1 as rPart6_s14

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 389 to 392 step 1 as rPart6_s15

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 392 to 395 step 1 as rPart6_s16

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 395 to 398 step 1 as rPart6_s17

theorem rPart6 : CertSideR3 pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 347 398 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) rPart6_s17)

end Collatz.RiseCapsR3.Cap22633.T070
