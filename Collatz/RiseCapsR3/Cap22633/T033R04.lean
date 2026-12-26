import Collatz.RiseCapsR3.Cap22633.T033Tab

namespace Collatz.RiseCapsR3.Cap22633.T033
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2806 to 2881 step 37 as rPart4_s1

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2881 to 2956 step 37 as rPart4_s2

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2956 to 3031 step 37 as rPart4_s3

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3031 to 3106 step 37 as rPart4_s4

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3106 to 3181 step 37 as rPart4_s5

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3181 to 3256 step 37 as rPart4_s6

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3256 to 3331 step 37 as rPart4_s7

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3331 to 3406 step 37 as rPart4_s8

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3406 to 3481 step 37 as rPart4_s9

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3481 to 3556 step 37 as rPart4_s10

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3556 to 3631 step 37 as rPart4_s11

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3631 to 3706 step 37 as rPart4_s12

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 3706 to 3728 step 37 as rPart4_s13

theorem rPart4 : CertSideR3 pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 2806 3728 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) rPart4_s13))

end Collatz.RiseCapsR3.Cap22633.T033
