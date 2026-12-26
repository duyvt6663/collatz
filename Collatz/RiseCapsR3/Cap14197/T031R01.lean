import Collatz.RiseCapsR3.Cap14197.T031Tab
import Collatz.RiseCapsR3.Cap14197.T030R01

namespace Collatz.RiseCapsR3.Cap14197.T031
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 0 to 63 step 15 as rPart1_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 63 to 89 step 10 as rPart1_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 89 to 109 step 8 as rPart1_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 109 to 126 step 7 as rPart1_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 126 to 141 step 6 as rPart1_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 141 to 154 step 6 as rPart1_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 154 to 166 step 5 as rPart1_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 166 to 178 step 5 as rPart1_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 178 to 189 step 5 as rPart1_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 189 to 199 step 4 as rPart1_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 199 to 209 step 4 as rPart1_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 209 to 218 step 4 as rPart1_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 218 to 227 step 4 as rPart1_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 227 to 236 step 4 as rPart1_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 236 to 244 step 3 as rPart1_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 244 to 252 step 3 as rPart1_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 252 to 260 step 3 as rPart1_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 260 to 268 step 3 as rPart1_s18

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 268 to 275 step 3 as rPart1_s19

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 275 to 282 step 3 as rPart1_s20

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 282 to 289 step 3 as rPart1_s21

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 289 to 296 step 3 as rPart1_s22

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 from 296 to 297 step 3 as rPart1_s23

theorem rPart1 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 21 5908 8 0 297 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)) (CertSideR3.join (CertSideR3.join rPart1_s21 rPart1_s22) rPart1_s23)))

end Collatz.RiseCapsR3.Cap14197.T031
