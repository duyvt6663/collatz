import Collatz.RiseCapsR3.Cap22633.T037Tab
import Collatz.RiseCapsR3.Cap22633.T036R01

namespace Collatz.RiseCapsR3.Cap22633.T037
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 0 to 96 step 37 as rPart1_s1

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 96 to 171 step 37 as rPart1_s2

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 171 to 246 step 37 as rPart1_s3

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 246 to 321 step 37 as rPart1_s4

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 321 to 396 step 37 as rPart1_s5

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 396 to 471 step 37 as rPart1_s6

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 471 to 546 step 37 as rPart1_s7

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 546 to 621 step 37 as rPart1_s8

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 621 to 696 step 37 as rPart1_s9

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 696 to 771 step 37 as rPart1_s10

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 771 to 846 step 37 as rPart1_s11

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 846 to 921 step 37 as rPart1_s12

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 921 to 996 step 37 as rPart1_s13

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 996 to 1058 step 37 as rPart1_s14

theorem rPart1 : CertSideR3 pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 0 1058 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join rPart1_s13 rPart1_s14)))

end Collatz.RiseCapsR3.Cap22633.T037
