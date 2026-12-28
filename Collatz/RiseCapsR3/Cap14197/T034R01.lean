import Collatz.RiseCapsR3.Cap14197.T034Tab

namespace Collatz.RiseCapsR3.Cap14197.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 0 to 4 step 1 as rPart1_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 4 to 8 step 1 as rPart1_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 8 to 12 step 1 as rPart1_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 12 to 16 step 1 as rPart1_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 16 to 20 step 1 as rPart1_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 20 to 24 step 1 as rPart1_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 24 to 28 step 1 as rPart1_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 28 to 32 step 1 as rPart1_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 32 to 36 step 1 as rPart1_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 36 to 40 step 1 as rPart1_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 40 to 44 step 1 as rPart1_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 44 to 48 step 1 as rPart1_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 48 to 52 step 1 as rPart1_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 52 to 56 step 1 as rPart1_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 56 to 60 step 1 as rPart1_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 60 to 61 step 1 as rPart1_s16

theorem rPart1 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 0 61 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16))))

end Collatz.RiseCapsR3.Cap14197.T034
