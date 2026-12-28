import Collatz.RiseCapsR3.Cap22633.T041Tab
import Collatz.RiseCapsR3.Cap22633.T040R01

namespace Collatz.RiseCapsR3.Cap22633.T041
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 0 to 96 step 37 as rPart1_s1

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 96 to 171 step 37 as rPart1_s2

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 171 to 246 step 37 as rPart1_s3

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 246 to 321 step 37 as rPart1_s4

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 321 to 396 step 37 as rPart1_s5

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 396 to 471 step 37 as rPart1_s6

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 471 to 546 step 37 as rPart1_s7

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 546 to 621 step 37 as rPart1_s8

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 621 to 696 step 37 as rPart1_s9

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 696 to 771 step 37 as rPart1_s10

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 771 to 802 step 37 as rPart1_s11

theorem rPart1 : CertSideR3 pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 0 802 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap22633.T041
