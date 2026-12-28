import Collatz.RiseCapsR3.Cap14197.T032Tab
import Collatz.RiseCapsR3.Cap14197.T031R05

namespace Collatz.RiseCapsR3.Cap14197.T032
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 221 to 226 step 1 as rPart4_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 226 to 231 step 1 as rPart4_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 231 to 236 step 1 as rPart4_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 236 to 241 step 1 as rPart4_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 241 to 246 step 1 as rPart4_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 246 to 251 step 1 as rPart4_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 251 to 256 step 1 as rPart4_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 256 to 261 step 1 as rPart4_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 261 to 266 step 1 as rPart4_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 266 to 271 step 1 as rPart4_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 271 to 276 step 1 as rPart4_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 276 to 281 step 1 as rPart4_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 281 to 286 step 1 as rPart4_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 286 to 291 step 1 as rPart4_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 291 to 296 step 1 as rPart4_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 296 to 301 step 1 as rPart4_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 301 to 307 step 1 as rPart4_s17

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 307 to 313 step 1 as rPart4_s18

theorem rPart4 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 221 313 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join rPart4_s17 rPart4_s18))

end Collatz.RiseCapsR3.Cap14197.T032
