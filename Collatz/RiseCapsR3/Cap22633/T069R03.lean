import Collatz.RiseCapsR3.Cap22633.T069Tab
import Collatz.RiseCapsR3.Cap22633.T068R06

namespace Collatz.RiseCapsR3.Cap22633.T069
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 104 to 107 step 1 as rPart3_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 107 to 110 step 1 as rPart3_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 110 to 113 step 1 as rPart3_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 113 to 116 step 1 as rPart3_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 116 to 119 step 1 as rPart3_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 119 to 122 step 1 as rPart3_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 122 to 125 step 1 as rPart3_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 125 to 128 step 1 as rPart3_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 128 to 131 step 1 as rPart3_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 131 to 134 step 1 as rPart3_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 134 to 137 step 1 as rPart3_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 137 to 140 step 1 as rPart3_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 140 to 143 step 1 as rPart3_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 143 to 146 step 1 as rPart3_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 146 to 149 step 1 as rPart3_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 149 to 152 step 1 as rPart3_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 152 to 155 step 1 as rPart3_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 155 to 156 step 1 as rPart3_s18

theorem rPart3 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 104 156 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join rPart3_s17 rPart3_s18))

end Collatz.RiseCapsR3.Cap22633.T069
