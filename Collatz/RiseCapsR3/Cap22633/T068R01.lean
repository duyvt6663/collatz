import Collatz.RiseCapsR3.Cap22633.T068Tab

namespace Collatz.RiseCapsR3.Cap22633.T068
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 0 to 45 step 10 as rPart1_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 45 to 63 step 7 as rPart1_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 63 to 77 step 6 as rPart1_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 77 to 89 step 5 as rPart1_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 89 to 100 step 4 as rPart1_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 100 to 110 step 4 as rPart1_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 110 to 119 step 4 as rPart1_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 119 to 127 step 3 as rPart1_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 127 to 135 step 3 as rPart1_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 135 to 142 step 3 as rPart1_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 142 to 149 step 3 as rPart1_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 149 to 156 step 3 as rPart1_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 156 to 162 step 2 as rPart1_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 162 to 168 step 2 as rPart1_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 168 to 174 step 2 as rPart1_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 174 to 180 step 2 as rPart1_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 180 to 186 step 2 as rPart1_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 186 to 192 step 2 as rPart1_s18

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 192 to 197 step 2 as rPart1_s19

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 197 to 198 step 2 as rPart1_s20

theorem rPart1 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 0 198 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)))

end Collatz.RiseCapsR3.Cap22633.T068
