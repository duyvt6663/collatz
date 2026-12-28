import Collatz.RiseCapsR3.Cap14197.T015Tab
import Collatz.RiseCapsR3.Cap14197.Batch002

namespace Collatz.RiseCapsR3.Cap14197.T015
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3512 to 3587 step 37 as rPart4_s1

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3587 to 3662 step 37 as rPart4_s2

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3662 to 3737 step 37 as rPart4_s3

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3737 to 3812 step 37 as rPart4_s4

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3812 to 3887 step 37 as rPart4_s5

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3887 to 3962 step 37 as rPart4_s6

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 3962 to 4037 step 37 as rPart4_s7

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4037 to 4112 step 37 as rPart4_s8

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4112 to 4187 step 37 as rPart4_s9

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4187 to 4262 step 37 as rPart4_s10

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4262 to 4337 step 37 as rPart4_s11

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4337 to 4412 step 37 as rPart4_s12

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4412 to 4487 step 37 as rPart4_s13

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4487 to 4562 step 37 as rPart4_s14

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4562 to 4640 step 37 as rPart4_s15

r3SideRPart pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 from 4640 to 4732 step 48 as rPart4_s16

theorem rPart4 : CertSideR3 pt 14197 14227 1 64 383 false 37 22 34 21 14215 3 3512 4732 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16))))

end Collatz.RiseCapsR3.Cap14197.T015
