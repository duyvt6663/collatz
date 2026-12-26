import Collatz.RiseCapsR3.Cap22633.T037Tab
import Collatz.RiseCapsR3.Cap22633.T036R03

namespace Collatz.RiseCapsR3.Cap22633.T037
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2095 to 2170 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2170 to 2245 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2245 to 2320 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2320 to 2395 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2395 to 2470 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2470 to 2545 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2545 to 2620 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2620 to 2695 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2695 to 2770 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2770 to 2845 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2845 to 2920 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2920 to 2995 step 37 as rPart3_s12

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 2995 to 3070 step 37 as rPart3_s13

r3SideRPart pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 from 3070 to 3132 step 37 as rPart3_s14

theorem rPart3 : CertSideR3 pt 22633 22660 1792 64 383 false 1163 681 34 24 20860 5 2095 3132 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join rPart3_s13 rPart3_s14)))

end Collatz.RiseCapsR3.Cap22633.T037
