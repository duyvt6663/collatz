import Collatz.RiseCapsR3.Cap22633.T068Tab
-- Order of compilation only: this file needs more memory than the others and is compiled after them.
import Collatz.RiseCapsR3.Cap22633.T067R05

namespace Collatz.RiseCapsR3.Cap22633.T068
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 198 to 203 step 1 as rPart2_s1

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 203 to 208 step 1 as rPart2_s2

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 208 to 213 step 1 as rPart2_s3

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 213 to 218 step 1 as rPart2_s4

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 218 to 223 step 1 as rPart2_s5

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 223 to 228 step 1 as rPart2_s6

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 228 to 233 step 1 as rPart2_s7

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 233 to 238 step 1 as rPart2_s8

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 238 to 242 step 1 as rPart2_s9

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 242 to 246 step 1 as rPart2_s10

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 246 to 250 step 1 as rPart2_s11

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 250 to 254 step 1 as rPart2_s12

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 254 to 258 step 1 as rPart2_s13

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 258 to 262 step 1 as rPart2_s14

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 262 to 266 step 1 as rPart2_s15

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 266 to 270 step 1 as rPart2_s16

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 270 to 274 step 1 as rPart2_s17

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 274 to 278 step 1 as rPart2_s18

r3SideRPart pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 from 278 to 280 step 1 as rPart2_s19

theorem rPart2 : CertSideR3 pt 22633 22660 5248 3840 13055 false 5726 3350 34 19 9746 16 198 280 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) rPart2_s19))

end Collatz.RiseCapsR3.Cap22633.T068
