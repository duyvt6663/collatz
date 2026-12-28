import Collatz.RiseCapsR3.Cap22633.T041Tab
import Collatz.RiseCapsR3.Cap22633.T040R02

namespace Collatz.RiseCapsR3.Cap22633.T041
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 802 to 877 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 877 to 952 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 952 to 1027 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1027 to 1102 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1102 to 1177 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1177 to 1252 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1252 to 1327 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1327 to 1402 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1402 to 1477 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1477 to 1552 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1552 to 1584 step 37 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 802 1584 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T041
