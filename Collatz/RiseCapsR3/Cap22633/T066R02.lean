import Collatz.RiseCapsR3.Cap22633.T066Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.HeavyL13

namespace Collatz.RiseCapsR3.Cap22633.T066
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 51 to 54 step 1 as rPart2_s1

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 54 to 57 step 1 as rPart2_s2

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 57 to 60 step 1 as rPart2_s3

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 60 to 63 step 1 as rPart2_s4

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 63 to 66 step 1 as rPart2_s5

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 66 to 69 step 1 as rPart2_s6

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 69 to 72 step 1 as rPart2_s7

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 72 to 75 step 1 as rPart2_s8

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 75 to 78 step 1 as rPart2_s9

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 78 to 81 step 1 as rPart2_s10

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 81 to 84 step 1 as rPart2_s11

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 84 to 87 step 1 as rPart2_s12

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 87 to 90 step 1 as rPart2_s13

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 90 to 93 step 1 as rPart2_s14

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 93 to 96 step 1 as rPart2_s15

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 96 to 99 step 1 as rPart2_s16

r3SideRPart pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 from 99 to 102 step 1 as rPart2_s17

theorem rPart2 : CertSideR3 pt 22633 22660 1 3840 13055 false 2416 1414 34 7225 11448 6 51 102 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) rPart2_s17)

end Collatz.RiseCapsR3.Cap22633.T066
