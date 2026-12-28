import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R08

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 459 to 462 step 1 as rPart10_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 462 to 465 step 1 as rPart10_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 465 to 468 step 1 as rPart10_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 468 to 471 step 1 as rPart10_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 471 to 474 step 1 as rPart10_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 474 to 477 step 1 as rPart10_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 477 to 480 step 1 as rPart10_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 480 to 483 step 1 as rPart10_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 483 to 486 step 1 as rPart10_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 486 to 489 step 1 as rPart10_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 489 to 492 step 1 as rPart10_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 492 to 495 step 1 as rPart10_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 495 to 498 step 1 as rPart10_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 498 to 501 step 1 as rPart10_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 501 to 504 step 1 as rPart10_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 504 to 507 step 1 as rPart10_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 507 to 510 step 1 as rPart10_s17

theorem rPart10 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 459 510 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart10_s1 rPart10_s2) (CertSideR3.join rPart10_s3 rPart10_s4)) (CertSideR3.join (CertSideR3.join rPart10_s5 rPart10_s6) (CertSideR3.join rPart10_s7 rPart10_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart10_s9 rPart10_s10) (CertSideR3.join rPart10_s11 rPart10_s12)) (CertSideR3.join (CertSideR3.join rPart10_s13 rPart10_s14) (CertSideR3.join rPart10_s15 rPart10_s16)))) rPart10_s17)

end Collatz.RiseCapsR3.Cap22633.T066
