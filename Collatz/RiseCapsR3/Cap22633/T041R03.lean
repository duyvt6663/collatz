import Collatz.RiseCapsR3.Cap22633.T041Tab
import Collatz.RiseCapsR3.Cap22633.T040R03

namespace Collatz.RiseCapsR3.Cap22633.T041
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1584 to 1659 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1659 to 1734 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1734 to 1809 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1809 to 1884 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1884 to 1959 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 1959 to 2034 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 2034 to 2109 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 from 2109 to 2132 step 37 as rPart3_s8

theorem rPart3 : CertSideR3 pt 22633 22660 10752 64 383 false 5598 3275 34 1244 11900 5 1584 2132 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8)))

end Collatz.RiseCapsR3.Cap22633.T041
