import Collatz.RiseCapsR3.Cap14197.T032Tab
import Collatz.RiseCapsR3.Cap14197.T032R01

namespace Collatz.RiseCapsR3.Cap14197.T032
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 313 to 319 step 1 as rPart5_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 319 to 325 step 1 as rPart5_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 325 to 331 step 1 as rPart5_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 331 to 337 step 1 as rPart5_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 337 to 343 step 1 as rPart5_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 343 to 349 step 1 as rPart5_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 349 to 355 step 1 as rPart5_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 355 to 361 step 1 as rPart5_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 361 to 367 step 1 as rPart5_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 367 to 373 step 1 as rPart5_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 373 to 379 step 1 as rPart5_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 379 to 385 step 1 as rPart5_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 385 to 391 step 1 as rPart5_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 391 to 397 step 1 as rPart5_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 397 to 404 step 1 as rPart5_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 404 to 411 step 2 as rPart5_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 411 to 418 step 2 as rPart5_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 418 to 422 step 2 as rPart5_s18

theorem rPart5 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 313 422 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s1 rPart5_s2) (CertSideR3.join rPart5_s3 rPart5_s4)) (CertSideR3.join (CertSideR3.join rPart5_s5 rPart5_s6) (CertSideR3.join rPart5_s7 rPart5_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart5_s9 rPart5_s10) (CertSideR3.join rPart5_s11 rPart5_s12)) (CertSideR3.join (CertSideR3.join rPart5_s13 rPart5_s14) (CertSideR3.join rPart5_s15 rPart5_s16)))) (CertSideR3.join rPart5_s17 rPart5_s18))

end Collatz.RiseCapsR3.Cap14197.T032
