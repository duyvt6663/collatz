import Collatz.RiseCapsR3.Cap22633.T069Tab
import Collatz.RiseCapsR3.Cap22633.T068R07

namespace Collatz.RiseCapsR3.Cap22633.T069
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 156 to 159 step 1 as rPart4_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 159 to 162 step 1 as rPart4_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 162 to 165 step 1 as rPart4_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 165 to 168 step 1 as rPart4_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 168 to 171 step 1 as rPart4_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 171 to 174 step 1 as rPart4_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 174 to 177 step 1 as rPart4_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 177 to 180 step 1 as rPart4_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 180 to 183 step 1 as rPart4_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 183 to 186 step 1 as rPart4_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 186 to 189 step 1 as rPart4_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 189 to 192 step 1 as rPart4_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 192 to 195 step 1 as rPart4_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 195 to 198 step 1 as rPart4_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 198 to 201 step 1 as rPart4_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 201 to 204 step 1 as rPart4_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 204 to 207 step 1 as rPart4_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 207 to 208 step 1 as rPart4_s18

theorem rPart4 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 156 208 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join rPart4_s17 rPart4_s18))

end Collatz.RiseCapsR3.Cap22633.T069
