import Collatz.RiseCapsR3.Cap14197.T019Tab
import Collatz.RiseCapsR3.Cap14197.T018R03

namespace Collatz.RiseCapsR3.Cap14197.T019
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 1676 to 1751 step 37 as rPart3_s1

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 1751 to 1826 step 37 as rPart3_s2

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 1826 to 1901 step 37 as rPart3_s3

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 1901 to 1976 step 37 as rPart3_s4

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 1976 to 2051 step 37 as rPart3_s5

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2051 to 2126 step 37 as rPart3_s6

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2126 to 2201 step 37 as rPart3_s7

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2201 to 2276 step 37 as rPart3_s8

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2276 to 2351 step 37 as rPart3_s9

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2351 to 2426 step 37 as rPart3_s10

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2426 to 2501 step 37 as rPart3_s11

theorem rPart3 : CertSideR3 pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 1676 2501 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) rPart3_s11))

end Collatz.RiseCapsR3.Cap14197.T019
