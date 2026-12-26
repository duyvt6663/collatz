import Collatz.RiseCapsR3.Cap22633.T028Tab
import Collatz.RiseCapsR3.Cap22633.T027R03

namespace Collatz.RiseCapsR3.Cap22633.T028
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1862 to 1937 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 1937 to 2012 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2012 to 2087 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2087 to 2162 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2162 to 2237 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2237 to 2312 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2312 to 2387 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2387 to 2462 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2462 to 2537 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2537 to 2612 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2612 to 2687 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2687 to 2762 step 37 as rPart3_s12

r3SideRPart pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 from 2762 to 2793 step 37 as rPart3_s13

theorem rPart3 : CertSideR3 pt 22633 22660 1 64 383 false 37 22 34 11302 22651 3 1862 2793 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) rPart3_s13))

end Collatz.RiseCapsR3.Cap22633.T028
