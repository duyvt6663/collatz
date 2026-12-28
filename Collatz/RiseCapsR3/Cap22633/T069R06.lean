import Collatz.RiseCapsR3.Cap22633.T069Tab
import Collatz.RiseCapsR3.Cap22633.T069R01

namespace Collatz.RiseCapsR3.Cap22633.T069
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 263 to 266 step 1 as rPart6_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 266 to 269 step 1 as rPart6_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 269 to 272 step 1 as rPart6_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 272 to 275 step 1 as rPart6_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 275 to 279 step 1 as rPart6_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 279 to 283 step 1 as rPart6_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 283 to 287 step 1 as rPart6_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 287 to 291 step 1 as rPart6_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 291 to 295 step 1 as rPart6_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 295 to 299 step 1 as rPart6_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 299 to 303 step 1 as rPart6_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 303 to 307 step 1 as rPart6_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 307 to 311 step 1 as rPart6_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 311 to 315 step 1 as rPart6_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 315 to 319 step 1 as rPart6_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 319 to 323 step 1 as rPart6_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 323 to 325 step 1 as rPart6_s17

theorem rPart6 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 263 325 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s1 rPart6_s2) (CertSideR3.join rPart6_s3 rPart6_s4)) (CertSideR3.join (CertSideR3.join rPart6_s5 rPart6_s6) (CertSideR3.join rPart6_s7 rPart6_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart6_s9 rPart6_s10) (CertSideR3.join rPart6_s11 rPart6_s12)) (CertSideR3.join (CertSideR3.join rPart6_s13 rPart6_s14) (CertSideR3.join rPart6_s15 rPart6_s16)))) rPart6_s17)

end Collatz.RiseCapsR3.Cap22633.T069
