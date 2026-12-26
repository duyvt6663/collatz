import Collatz.RiseCapsR3.Cap22633.T070Tab

namespace Collatz.RiseCapsR3.Cap22633.T070
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 191 to 194 step 1 as rPart3_s1

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 194 to 197 step 1 as rPart3_s2

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 197 to 200 step 1 as rPart3_s3

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 200 to 203 step 1 as rPart3_s4

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 203 to 206 step 1 as rPart3_s5

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 206 to 209 step 1 as rPart3_s6

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 209 to 212 step 1 as rPart3_s7

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 212 to 215 step 1 as rPart3_s8

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 215 to 218 step 1 as rPart3_s9

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 218 to 221 step 1 as rPart3_s10

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 221 to 224 step 1 as rPart3_s11

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 224 to 227 step 1 as rPart3_s12

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 227 to 230 step 1 as rPart3_s13

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 230 to 233 step 1 as rPart3_s14

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 233 to 236 step 1 as rPart3_s15

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 236 to 239 step 1 as rPart3_s16

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 239 to 242 step 1 as rPart3_s17

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 242 to 243 step 1 as rPart3_s18

theorem rPart3 : CertSideR3 pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 191 243 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join rPart3_s17 rPart3_s18))

end Collatz.RiseCapsR3.Cap22633.T070
