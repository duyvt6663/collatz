import Collatz.RiseCapsR3.Cap22633.T035Tab
import Collatz.RiseCapsR3.Cap22633.T034R04

namespace Collatz.RiseCapsR3.Cap22633.T035
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2746 to 2821 step 37 as rPart4_s1

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2821 to 2896 step 37 as rPart4_s2

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2896 to 2971 step 37 as rPart4_s3

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 2971 to 3046 step 37 as rPart4_s4

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3046 to 3121 step 37 as rPart4_s5

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3121 to 3196 step 37 as rPart4_s6

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3196 to 3271 step 37 as rPart4_s7

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3271 to 3346 step 37 as rPart4_s8

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3346 to 3421 step 37 as rPart4_s9

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3421 to 3496 step 37 as rPart4_s10

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3496 to 3571 step 37 as rPart4_s11

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3571 to 3646 step 37 as rPart4_s12

r3SideRPart pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 from 3646 to 3648 step 37 as rPart4_s13

theorem rPart4 : CertSideR3 pt 22633 22660 896 64 383 false 601 352 34 22 10965 3 2746 3648 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) rPart4_s13))

end Collatz.RiseCapsR3.Cap22633.T035
