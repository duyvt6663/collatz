import Collatz.RiseCapsR3.Cap14197.T032Tab
import Collatz.RiseCapsR3.Cap14197.T031R06

namespace Collatz.RiseCapsR3.Cap14197.T032
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 140 to 144 step 1 as rPart3_s1

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 144 to 148 step 1 as rPart3_s2

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 148 to 153 step 1 as rPart3_s3

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 153 to 158 step 1 as rPart3_s4

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 158 to 163 step 1 as rPart3_s5

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 163 to 168 step 1 as rPart3_s6

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 168 to 173 step 1 as rPart3_s7

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 173 to 178 step 1 as rPart3_s8

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 178 to 183 step 1 as rPart3_s9

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 183 to 188 step 1 as rPart3_s10

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 188 to 193 step 1 as rPart3_s11

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 193 to 198 step 1 as rPart3_s12

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 198 to 203 step 1 as rPart3_s13

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 203 to 208 step 1 as rPart3_s14

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 208 to 213 step 1 as rPart3_s15

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 213 to 218 step 1 as rPart3_s16

r3SideRPart pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 from 218 to 221 step 1 as rPart3_s17

theorem rPart3 : CertSideR3 pt 14197 14227 1 1792 1792 true 1126 659 34 5909 14215 8 140 221 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) rPart3_s17)

end Collatz.RiseCapsR3.Cap14197.T032
