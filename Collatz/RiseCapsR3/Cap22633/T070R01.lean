import Collatz.RiseCapsR3.Cap22633.T070Tab
import Collatz.RiseCapsR3.Cap22633.T069R06

namespace Collatz.RiseCapsR3.Cap22633.T070
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 0 to 32 step 6 as rPart1_s1

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 32 to 45 step 4 as rPart1_s2

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 45 to 55 step 3 as rPart1_s3

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 55 to 63 step 2 as rPart1_s4

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 63 to 70 step 2 as rPart1_s5

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 70 to 77 step 1 as rPart1_s6

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 77 to 83 step 1 as rPart1_s7

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 83 to 89 step 1 as rPart1_s8

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 89 to 94 step 1 as rPart1_s9

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 94 to 99 step 1 as rPart1_s10

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 99 to 104 step 1 as rPart1_s11

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 104 to 109 step 1 as rPart1_s12

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 109 to 114 step 1 as rPart1_s13

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 114 to 118 step 1 as rPart1_s14

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 118 to 122 step 1 as rPart1_s15

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 122 to 126 step 1 as rPart1_s16

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 126 to 130 step 1 as rPart1_s17

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 130 to 134 step 1 as rPart1_s18

r3SideRPart pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 from 134 to 135 step 1 as rPart1_s19

theorem rPart1 : CertSideR3 pt 22633 22660 8704 3840 13055 false 7478 4375 34 427 13948 34 0 135 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) rPart1_s19))

end Collatz.RiseCapsR3.Cap22633.T070
