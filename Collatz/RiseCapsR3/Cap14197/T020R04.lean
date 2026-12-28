import Collatz.RiseCapsR3.Cap14197.T020Tab

namespace Collatz.RiseCapsR3.Cap14197.T020
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2372 to 2447 step 37 as rPart4_s1

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2447 to 2522 step 37 as rPart4_s2

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2522 to 2597 step 37 as rPart4_s3

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2597 to 2672 step 37 as rPart4_s4

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2672 to 2747 step 37 as rPart4_s5

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2747 to 2822 step 37 as rPart4_s6

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2822 to 2897 step 37 as rPart4_s7

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2897 to 2972 step 37 as rPart4_s8

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 2972 to 3047 step 37 as rPart4_s9

r3SideRPart pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 from 3047 to 3101 step 37 as rPart4_s10

theorem rPart4 : CertSideR3 pt 14197 14227 1792 64 383 false 1166 683 34 21 12424 4 2372 3101 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join rPart4_s9 rPart4_s10))

end Collatz.RiseCapsR3.Cap14197.T020
