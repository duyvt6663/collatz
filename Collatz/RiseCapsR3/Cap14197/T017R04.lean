import Collatz.RiseCapsR3.Cap14197.T017Tab

namespace Collatz.RiseCapsR3.Cap14197.T017
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2633 to 2708 step 37 as rPart4_s1

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2708 to 2783 step 37 as rPart4_s2

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2783 to 2858 step 37 as rPart4_s3

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2858 to 2933 step 37 as rPart4_s4

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2933 to 3008 step 37 as rPart4_s5

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 3008 to 3083 step 37 as rPart4_s6

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 3083 to 3158 step 37 as rPart4_s7

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 3158 to 3233 step 37 as rPart4_s8

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 3233 to 3308 step 37 as rPart4_s9

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 3308 to 3383 step 37 as rPart4_s10

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 3383 to 3458 step 37 as rPart4_s11

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 3458 to 3509 step 37 as rPart4_s12

theorem rPart4 : CertSideR3 pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 2633 3509 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)))

end Collatz.RiseCapsR3.Cap14197.T017
