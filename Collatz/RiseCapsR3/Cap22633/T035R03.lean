import Collatz.RiseCapsR3.Cap22633.T035Tab
import Collatz.RiseCapsR3.Cap22633.T034R03

namespace Collatz.RiseCapsR3.Cap22633.T035
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1842 to 1917 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1917 to 1992 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 1992 to 2067 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2067 to 2142 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2142 to 2217 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2217 to 2292 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2292 to 2367 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2367 to 2442 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2442 to 2517 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2517 to 2592 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2592 to 2667 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2667 to 2742 step 37 as rPart3_s12

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2742 to 2746 step 37 as rPart3_s13

theorem rPart3 : CertSideR3 pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 1842 2746 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) rPart3_s13))

end Collatz.RiseCapsR3.Cap22633.T035
