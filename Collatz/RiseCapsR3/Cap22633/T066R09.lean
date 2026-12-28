import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R07

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 408 to 411 step 1 as rPart9_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 411 to 414 step 1 as rPart9_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 414 to 417 step 1 as rPart9_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 417 to 420 step 1 as rPart9_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 420 to 423 step 1 as rPart9_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 423 to 426 step 1 as rPart9_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 426 to 429 step 1 as rPart9_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 429 to 432 step 1 as rPart9_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 432 to 435 step 1 as rPart9_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 435 to 438 step 1 as rPart9_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 438 to 441 step 1 as rPart9_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 441 to 444 step 1 as rPart9_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 444 to 447 step 1 as rPart9_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 447 to 450 step 1 as rPart9_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 450 to 453 step 1 as rPart9_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 453 to 456 step 1 as rPart9_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 456 to 459 step 1 as rPart9_s17

theorem rPart9 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 408 459 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart9_s1 rPart9_s2) (CertSideR3.join rPart9_s3 rPart9_s4)) (CertSideR3.join (CertSideR3.join rPart9_s5 rPart9_s6) (CertSideR3.join rPart9_s7 rPart9_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart9_s9 rPart9_s10) (CertSideR3.join rPart9_s11 rPart9_s12)) (CertSideR3.join (CertSideR3.join rPart9_s13 rPart9_s14) (CertSideR3.join rPart9_s15 rPart9_s16)))) rPart9_s17)

end Collatz.RiseCapsR3.Cap22633.T066
