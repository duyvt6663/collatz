import Collatz.RiseCapsR3.Cap14197.T033Tab
import Collatz.RiseCapsR3.Cap14197.T032R07

namespace Collatz.RiseCapsR3.Cap14197.T033
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 277 to 284 step 2 as rPart2_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 284 to 290 step 2 as rPart2_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 290 to 296 step 2 as rPart2_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 296 to 302 step 2 as rPart2_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 302 to 308 step 2 as rPart2_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 308 to 314 step 2 as rPart2_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 314 to 320 step 2 as rPart2_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 320 to 326 step 2 as rPart2_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 326 to 332 step 2 as rPart2_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 332 to 338 step 2 as rPart2_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 338 to 343 step 2 as rPart2_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 343 to 348 step 2 as rPart2_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 348 to 353 step 2 as rPart2_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 353 to 358 step 2 as rPart2_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 358 to 363 step 2 as rPart2_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 363 to 368 step 2 as rPart2_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 368 to 373 step 2 as rPart2_s17

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 373 to 378 step 2 as rPart2_s18

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 378 to 383 step 2 as rPart2_s19

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 383 to 388 step 2 as rPart2_s20

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 from 388 to 392 step 2 as rPart2_s21

theorem rPart2 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 21 6212 9 277 392 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) rPart2_s21))

end Collatz.RiseCapsR3.Cap14197.T033
