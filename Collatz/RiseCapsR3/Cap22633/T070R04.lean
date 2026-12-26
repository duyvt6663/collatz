import Collatz.RiseCapsR3.Cap22633.T070Tab
import Collatz.RiseCapsR3.Cap22633.T069R05

namespace Collatz.RiseCapsR3.Cap22633.T070
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 243 to 246 step 1 as rPart4_s1

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 246 to 249 step 1 as rPart4_s2

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 249 to 252 step 1 as rPart4_s3

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 252 to 255 step 1 as rPart4_s4

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 255 to 258 step 1 as rPart4_s5

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 258 to 261 step 1 as rPart4_s6

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 261 to 264 step 1 as rPart4_s7

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 264 to 267 step 1 as rPart4_s8

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 267 to 270 step 1 as rPart4_s9

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 270 to 273 step 1 as rPart4_s10

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 273 to 276 step 1 as rPart4_s11

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 276 to 279 step 1 as rPart4_s12

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 279 to 282 step 1 as rPart4_s13

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 282 to 285 step 1 as rPart4_s14

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 285 to 288 step 1 as rPart4_s15

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 288 to 291 step 1 as rPart4_s16

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 291 to 294 step 1 as rPart4_s17

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 294 to 295 step 1 as rPart4_s18

theorem rPart4 : CertSideR3 pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 243 295 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join rPart4_s17 rPart4_s18))

end Collatz.RiseCapsR3.Cap22633.T070
