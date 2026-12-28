import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R05

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 306 to 309 step 1 as rPart7_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 309 to 312 step 1 as rPart7_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 312 to 315 step 1 as rPart7_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 315 to 318 step 1 as rPart7_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 318 to 321 step 1 as rPart7_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 321 to 324 step 1 as rPart7_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 324 to 327 step 1 as rPart7_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 327 to 330 step 1 as rPart7_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 330 to 333 step 1 as rPart7_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 333 to 336 step 1 as rPart7_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 336 to 339 step 1 as rPart7_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 339 to 342 step 1 as rPart7_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 342 to 345 step 1 as rPart7_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 345 to 348 step 1 as rPart7_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 348 to 351 step 1 as rPart7_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 351 to 354 step 1 as rPart7_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 354 to 357 step 1 as rPart7_s17

theorem rPart7 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 306 357 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s1 rPart7_s2) (CertSideR3.join rPart7_s3 rPart7_s4)) (CertSideR3.join (CertSideR3.join rPart7_s5 rPart7_s6) (CertSideR3.join rPart7_s7 rPart7_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart7_s9 rPart7_s10) (CertSideR3.join rPart7_s11 rPart7_s12)) (CertSideR3.join (CertSideR3.join rPart7_s13 rPart7_s14) (CertSideR3.join rPart7_s15 rPart7_s16)))) rPart7_s17)

end Collatz.RiseCapsR3.Cap22633.T066
