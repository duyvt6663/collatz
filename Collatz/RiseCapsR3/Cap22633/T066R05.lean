import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T066R03

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 204 to 207 step 1 as rPart5_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 207 to 210 step 1 as rPart5_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 210 to 213 step 1 as rPart5_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 213 to 216 step 1 as rPart5_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 216 to 219 step 1 as rPart5_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 219 to 222 step 1 as rPart5_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 222 to 225 step 1 as rPart5_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 225 to 228 step 1 as rPart5_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 228 to 231 step 1 as rPart5_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 231 to 234 step 1 as rPart5_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 234 to 237 step 1 as rPart5_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 237 to 240 step 1 as rPart5_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 240 to 243 step 1 as rPart5_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 243 to 246 step 1 as rPart5_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 246 to 249 step 1 as rPart5_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 249 to 252 step 1 as rPart5_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 252 to 255 step 1 as rPart5_s17

theorem rPart5 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 204 255 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) rPart5_s17)

end Collatz.RiseCapsR3.Cap22633.T066
