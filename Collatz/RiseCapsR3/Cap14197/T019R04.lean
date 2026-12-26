import Collatz.RiseCapsR3.Cap14197.T019Tab

namespace Collatz.RiseCapsR3.Cap14197.T019
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2501 to 2576 step 37 as rPart4_s1

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2576 to 2651 step 37 as rPart4_s2

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2651 to 2726 step 37 as rPart4_s3

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2726 to 2801 step 37 as rPart4_s4

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2801 to 2876 step 37 as rPart4_s5

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2876 to 2951 step 37 as rPart4_s6

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 2951 to 3026 step 37 as rPart4_s7

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 3026 to 3101 step 37 as rPart4_s8

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 3101 to 3176 step 37 as rPart4_s9

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 3176 to 3251 step 37 as rPart4_s10

r3SideRPart pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 from 3251 to 3325 step 37 as rPart4_s11

theorem rPart4 : CertSideR3 pt 14197 14227 896 64 383 false 602 353 34 21 13320 4 2501 3325 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) rPart4_s11))

end Collatz.RiseCapsR3.Cap14197.T019
