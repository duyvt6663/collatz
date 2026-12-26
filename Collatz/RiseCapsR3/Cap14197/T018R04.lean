import Collatz.RiseCapsR3.Cap14197.T018Tab

namespace Collatz.RiseCapsR3.Cap14197.T018
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3463 to 3538 step 37 as rPart4_s1

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3538 to 3613 step 37 as rPart4_s2

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3613 to 3688 step 37 as rPart4_s3

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3688 to 3763 step 37 as rPart4_s4

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3763 to 3838 step 37 as rPart4_s5

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3838 to 3913 step 37 as rPart4_s6

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3913 to 3988 step 37 as rPart4_s7

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 3988 to 4063 step 37 as rPart4_s8

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 4063 to 4138 step 37 as rPart4_s9

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 4138 to 4213 step 37 as rPart4_s10

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 4213 to 4288 step 37 as rPart4_s11

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 4288 to 4363 step 37 as rPart4_s12

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 4363 to 4438 step 37 as rPart4_s13

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 4438 to 4513 step 37 as rPart4_s14

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 4513 to 4588 step 37 as rPart4_s15

r3SideRPart pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 from 4588 to 4604 step 37 as rPart4_s16

theorem rPart4 : CertSideR3 pt 14197 14227 384 64 383 false 280 164 34 21 13832 3 3463 4604 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16))))

end Collatz.RiseCapsR3.Cap14197.T018
