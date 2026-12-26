import Collatz.RiseCapsR3.Cap14197.T034Tab
import Collatz.RiseCapsR3.Cap14197.T033R05

namespace Collatz.RiseCapsR3.Cap14197.T034
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 127 to 131 step 1 as rPart3_s1

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 131 to 135 step 1 as rPart3_s2

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 135 to 139 step 1 as rPart3_s3

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 139 to 143 step 1 as rPart3_s4

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 143 to 147 step 1 as rPart3_s5

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 147 to 151 step 1 as rPart3_s6

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 151 to 155 step 1 as rPart3_s7

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 155 to 159 step 1 as rPart3_s8

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 159 to 163 step 1 as rPart3_s9

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 163 to 167 step 1 as rPart3_s10

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 167 to 172 step 1 as rPart3_s11

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 172 to 177 step 2 as rPart3_s12

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 177 to 182 step 2 as rPart3_s13

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 182 to 187 step 2 as rPart3_s14

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 187 to 192 step 2 as rPart3_s15

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 192 to 197 step 2 as rPart3_s16

r3SideRPart pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 from 197 to 199 step 2 as rPart3_s17

theorem rPart3 : CertSideR3 pt 14197 14227 1792 1792 1792 true 2257 1321 34 6213 12424 9 127 199 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) rPart3_s17)

end Collatz.RiseCapsR3.Cap14197.T034
