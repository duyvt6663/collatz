import Collatz.RiseCapsR3.Cap22633.T015Tab
import Collatz.RiseCapsR3.Cap22633.T014R02

namespace Collatz.RiseCapsR3.Cap22633.T015
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 10877 to 11921 step 128 as rPart2_s1

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 11921 to 12965 step 128 as rPart2_s2

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 12965 to 14009 step 128 as rPart2_s3

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 14009 to 15053 step 128 as rPart2_s4

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 15053 to 16097 step 128 as rPart2_s5

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 16097 to 17141 step 128 as rPart2_s6

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 17141 to 18185 step 128 as rPart2_s7

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 18185 to 19229 step 128 as rPart2_s8

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 19229 to 20273 step 128 as rPart2_s9

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 20273 to 21317 step 128 as rPart2_s10

r3SideRPart pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 from 21317 to 21747 step 128 as rPart2_s11

theorem rPart2 : CertSideR3 pt 22633 22660 384 1 23 false 239 140 34 21 22268 1 10877 21747 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) rPart2_s11))

end Collatz.RiseCapsR3.Cap22633.T015
