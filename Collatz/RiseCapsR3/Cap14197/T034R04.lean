import Collatz.RiseCapsR3.Cap14197.T034Tab
import Collatz.RiseCapsR3.Cap14197.T033R06

namespace Collatz.RiseCapsR3.Cap14197.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 199 to 204 step 1 as rPart4_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 204 to 209 step 1 as rPart4_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 209 to 214 step 1 as rPart4_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 214 to 219 step 1 as rPart4_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 219 to 224 step 1 as rPart4_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 224 to 229 step 1 as rPart4_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 229 to 234 step 1 as rPart4_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 234 to 239 step 1 as rPart4_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 239 to 244 step 1 as rPart4_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 244 to 249 step 1 as rPart4_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 249 to 254 step 1 as rPart4_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 254 to 259 step 1 as rPart4_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 259 to 264 step 1 as rPart4_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 264 to 269 step 1 as rPart4_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 269 to 274 step 1 as rPart4_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 274 to 279 step 1 as rPart4_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 279 to 281 step 1 as rPart4_s17

theorem rPart4 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 199 281 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) rPart4_s17)

end Collatz.RiseCapsR3.Cap14197.T034
