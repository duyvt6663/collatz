import Collatz.RiseCapsR3.Cap22633.T033Tab
import Collatz.RiseCapsR3.Cap22633.T032R03

namespace Collatz.RiseCapsR3.Cap22633.T033
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 1882 to 1957 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 1957 to 2032 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2032 to 2107 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2107 to 2182 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2182 to 2257 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2257 to 2332 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2332 to 2407 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2407 to 2482 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2482 to 2557 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2557 to 2632 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2632 to 2707 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2707 to 2782 step 37 as rPart3_s12

r3SideRPart pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 from 2782 to 2806 step 37 as rPart3_s13

theorem rPart3 : CertSideR3 pt 22633 22660 384 64 383 false 277 163 34 22 11205 3 1882 2806 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) rPart3_s13))

end Collatz.RiseCapsR3.Cap22633.T033
