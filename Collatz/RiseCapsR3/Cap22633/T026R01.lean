import Collatz.RiseCapsR3.Cap22633.T026Tab
import Collatz.RiseCapsR3.Cap22633.T025R01

namespace Collatz.RiseCapsR3.Cap22633.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 0 to 613 step 128 as rPart1_s1

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 613 to 1213 step 128 as rPart1_s2

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 1213 to 1813 step 128 as rPart1_s3

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 1813 to 2413 step 128 as rPart1_s4

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 2413 to 3013 step 128 as rPart1_s5

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 3013 to 3613 step 128 as rPart1_s6

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 3613 to 4213 step 128 as rPart1_s7

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 4213 to 4813 step 128 as rPart1_s8

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 4813 to 5413 step 128 as rPart1_s9

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 5413 to 6013 step 128 as rPart1_s10

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 6013 to 6263 step 128 as rPart1_s11

theorem rPart1 : CertSideR3 pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 0 6263 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) rPart1_s11))

end Collatz.RiseCapsR3.Cap22633.T026
