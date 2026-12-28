import Collatz.RiseCapsR3.Cap14197.T033Tab

namespace Collatz.RiseCapsR3.Cap14197.T033
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 0 to 59 step 14 as rPart1_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 59 to 83 step 10 as rPart1_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 83 to 102 step 8 as rPart1_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 102 to 118 step 7 as rPart1_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 118 to 132 step 6 as rPart1_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 132 to 145 step 5 as rPart1_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 145 to 157 step 5 as rPart1_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 157 to 168 step 5 as rPart1_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 168 to 178 step 4 as rPart1_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 178 to 188 step 4 as rPart1_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 188 to 197 step 4 as rPart1_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 197 to 206 step 4 as rPart1_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 206 to 215 step 3 as rPart1_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 215 to 223 step 3 as rPart1_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 223 to 231 step 3 as rPart1_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 231 to 239 step 3 as rPart1_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 239 to 246 step 3 as rPart1_s17

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 246 to 253 step 3 as rPart1_s18

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 253 to 260 step 3 as rPart1_s19

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 260 to 267 step 3 as rPart1_s20

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 267 to 274 step 3 as rPart1_s21

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 274 to 277 step 3 as rPart1_s22

theorem rPart1 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 0 277 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)) (CertSideR3.join rPart1_s21 rPart1_s22)))

end Collatz.RiseCapsR3.Cap14197.T033
