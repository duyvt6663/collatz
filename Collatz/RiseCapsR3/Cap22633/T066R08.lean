import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R06

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 357 to 360 step 1 as rPart8_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 360 to 363 step 1 as rPart8_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 363 to 366 step 1 as rPart8_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 366 to 369 step 1 as rPart8_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 369 to 372 step 1 as rPart8_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 372 to 375 step 1 as rPart8_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 375 to 378 step 1 as rPart8_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 378 to 381 step 1 as rPart8_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 381 to 384 step 1 as rPart8_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 384 to 387 step 1 as rPart8_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 387 to 390 step 1 as rPart8_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 390 to 393 step 1 as rPart8_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 393 to 396 step 1 as rPart8_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 396 to 399 step 1 as rPart8_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 399 to 402 step 1 as rPart8_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 402 to 405 step 1 as rPart8_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 405 to 408 step 1 as rPart8_s17

theorem rPart8 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 357 408 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s1 rPart8_s2) (CertSideR3.join rPart8_s3 rPart8_s4)) (CertSideR3.join (CertSideR3.join rPart8_s5 rPart8_s6) (CertSideR3.join rPart8_s7 rPart8_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart8_s9 rPart8_s10) (CertSideR3.join rPart8_s11 rPart8_s12)) (CertSideR3.join (CertSideR3.join rPart8_s13 rPart8_s14) (CertSideR3.join rPart8_s15 rPart8_s16)))) rPart8_s17)

end Collatz.RiseCapsR3.Cap22633.T066
