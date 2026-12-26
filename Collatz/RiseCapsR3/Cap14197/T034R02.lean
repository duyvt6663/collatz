import Collatz.RiseCapsR3.Cap14197.T034Tab
import Collatz.RiseCapsR3.Cap14197.T033R04

namespace Collatz.RiseCapsR3.Cap14197.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 61 to 65 step 1 as rPart2_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 65 to 69 step 1 as rPart2_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 69 to 73 step 1 as rPart2_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 73 to 77 step 1 as rPart2_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 77 to 81 step 1 as rPart2_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 81 to 85 step 1 as rPart2_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 85 to 89 step 1 as rPart2_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 89 to 93 step 1 as rPart2_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 93 to 97 step 1 as rPart2_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 97 to 101 step 1 as rPart2_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 101 to 105 step 1 as rPart2_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 105 to 109 step 1 as rPart2_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 109 to 113 step 1 as rPart2_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 113 to 117 step 1 as rPart2_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 117 to 121 step 1 as rPart2_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 121 to 125 step 1 as rPart2_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 125 to 127 step 1 as rPart2_s17

theorem rPart2 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 61 127 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) rPart2_s17)

end Collatz.RiseCapsR3.Cap14197.T034
