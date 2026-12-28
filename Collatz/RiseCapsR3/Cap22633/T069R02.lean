import Collatz.RiseCapsR3.Cap22633.T069Tab

namespace Collatz.RiseCapsR3.Cap22633.T069
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 52 to 55 step 1 as rPart2_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 55 to 58 step 1 as rPart2_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 58 to 61 step 1 as rPart2_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 61 to 64 step 1 as rPart2_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 64 to 67 step 1 as rPart2_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 67 to 70 step 1 as rPart2_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 70 to 73 step 1 as rPart2_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 73 to 76 step 1 as rPart2_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 76 to 79 step 1 as rPart2_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 79 to 82 step 1 as rPart2_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 82 to 85 step 1 as rPart2_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 85 to 88 step 1 as rPart2_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 88 to 91 step 1 as rPart2_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 91 to 94 step 1 as rPart2_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 94 to 97 step 1 as rPart2_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 97 to 100 step 1 as rPart2_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 100 to 103 step 1 as rPart2_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 from 103 to 104 step 1 as rPart2_s18

theorem rPart2 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 9747 17404 16 52 104 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join rPart2_s17 rPart2_s18))

end Collatz.RiseCapsR3.Cap22633.T069
