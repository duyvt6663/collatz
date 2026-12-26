import Collatz.RiseCapsR3.Cap22633.T070Tab
import Collatz.RiseCapsR3.Cap22633.T069R07

namespace Collatz.RiseCapsR3.Cap22633.T070
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 135 to 139 step 1 as rPart2_s1

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 139 to 143 step 1 as rPart2_s2

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 143 to 147 step 1 as rPart2_s3

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 147 to 151 step 1 as rPart2_s4

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 151 to 154 step 1 as rPart2_s5

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 154 to 157 step 1 as rPart2_s6

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 157 to 160 step 1 as rPart2_s7

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 160 to 163 step 1 as rPart2_s8

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 163 to 166 step 1 as rPart2_s9

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 166 to 169 step 1 as rPart2_s10

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 169 to 172 step 1 as rPart2_s11

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 172 to 175 step 1 as rPart2_s12

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 175 to 178 step 1 as rPart2_s13

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 178 to 181 step 1 as rPart2_s14

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 181 to 184 step 1 as rPart2_s15

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 184 to 187 step 1 as rPart2_s16

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 187 to 190 step 1 as rPart2_s17

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 190 to 191 step 1 as rPart2_s18

theorem rPart2 : CertSideR3 pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 135 191 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join rPart2_s17 rPart2_s18))

end Collatz.RiseCapsR3.Cap22633.T070
