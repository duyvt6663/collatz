import Collatz.RiseCapsR3.Cap22633.T026Tab
import Collatz.RiseCapsR3.Cap22633.T025R02

namespace Collatz.RiseCapsR3.Cap22633.T026
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 6263 to 6863 step 128 as rPart2_s1

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 6863 to 7463 step 128 as rPart2_s2

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 7463 to 8063 step 128 as rPart2_s3

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 8063 to 8663 step 128 as rPart2_s4

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 8663 to 9263 step 128 as rPart2_s5

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 9263 to 9863 step 128 as rPart2_s6

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 9863 to 10463 step 128 as rPart2_s7

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 10463 to 11063 step 128 as rPart2_s8

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 11063 to 11663 step 128 as rPart2_s9

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 11663 to 12263 step 128 as rPart2_s10

r3SideRPart pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 from 12263 to 12513 step 128 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 5248 24 63 false 3322 1944 34 22 17404 1 6263 12513 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T026
