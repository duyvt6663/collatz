import Collatz.RiseCapsR3.Cap14197.T017Tab
import Collatz.RiseCapsR3.Cap14197.T016R03

namespace Collatz.RiseCapsR3.Cap14197.T017
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1764 to 1839 step 37 as rPart3_s1

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1839 to 1914 step 37 as rPart3_s2

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1914 to 1989 step 37 as rPart3_s3

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 1989 to 2064 step 37 as rPart3_s4

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2064 to 2139 step 37 as rPart3_s5

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2139 to 2214 step 37 as rPart3_s6

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2214 to 2289 step 37 as rPart3_s7

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2289 to 2364 step 37 as rPart3_s8

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2364 to 2439 step 37 as rPart3_s9

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2439 to 2514 step 37 as rPart3_s10

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2514 to 2589 step 37 as rPart3_s11

r3SideRPart pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 from 2589 to 2633 step 37 as rPart3_s12

theorem rPart3 : CertSideR3 pt 14197 14227 160 64 383 false 138 81 34 21 14056 4 1764 2633 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)))

end Collatz.RiseCapsR3.Cap14197.T017
