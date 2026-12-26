import Collatz.RiseCapsR3.Cap22633.T071Tab

namespace Collatz.RiseCapsR3.Cap22633.T071
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 193 to 199 step 2 as rPart2_s1

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 199 to 205 step 2 as rPart2_s2

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 205 to 211 step 2 as rPart2_s3

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 211 to 217 step 2 as rPart2_s4

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 217 to 223 step 2 as rPart2_s5

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 223 to 229 step 2 as rPart2_s6

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 229 to 235 step 2 as rPart2_s7

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 235 to 241 step 2 as rPart2_s8

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 241 to 247 step 2 as rPart2_s9

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 247 to 253 step 2 as rPart2_s10

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 253 to 259 step 2 as rPart2_s11

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 259 to 265 step 2 as rPart2_s12

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 265 to 271 step 2 as rPart2_s13

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 271 to 277 step 2 as rPart2_s14

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 277 to 283 step 2 as rPart2_s15

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 283 to 289 step 2 as rPart2_s16

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 289 to 295 step 2 as rPart2_s17

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 295 to 301 step 2 as rPart2_s18

r3SideRPart pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 from 301 to 302 step 2 as rPart2_s19

theorem rPart2 : CertSideR3 pt 22633 22660 10752 3840 13055 false 5598 3275 34 3619 11900 16 193 302 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) rPart2_s19))

end Collatz.RiseCapsR3.Cap22633.T071
