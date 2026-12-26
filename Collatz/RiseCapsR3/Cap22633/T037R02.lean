import Collatz.RiseCapsR3.Cap22633.T037Tab
import Collatz.RiseCapsR3.Cap22633.T036R02

namespace Collatz.RiseCapsR3.Cap22633.T037
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1058 to 1133 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1133 to 1208 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1208 to 1283 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1283 to 1358 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1358 to 1433 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1433 to 1508 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1508 to 1583 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1583 to 1658 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1658 to 1733 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1733 to 1808 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1808 to 1883 step 37 as rPart2_s11

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1883 to 1958 step 37 as rPart2_s12

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 1958 to 2033 step 37 as rPart2_s13

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2033 to 2095 step 37 as rPart2_s14

theorem rPart2 : CertSideR3 pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 1058 2095 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join rPart2_s13 rPart2_s14)))

end Collatz.RiseCapsR3.Cap22633.T037
