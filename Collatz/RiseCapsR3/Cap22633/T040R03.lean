import Collatz.RiseCapsR3.Cap22633.T040Tab
import Collatz.RiseCapsR3.Cap22633.T039R03

namespace Collatz.RiseCapsR3.Cap22633.T040
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2916 to 2991 step 37 as rPart3_s1

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2991 to 3066 step 37 as rPart3_s2

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3066 to 3141 step 37 as rPart3_s3

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3141 to 3216 step 37 as rPart3_s4

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3216 to 3291 step 37 as rPart3_s5

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3291 to 3366 step 37 as rPart3_s6

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3366 to 3441 step 37 as rPart3_s7

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3441 to 3516 step 37 as rPart3_s8

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3516 to 3591 step 37 as rPart3_s9

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3591 to 3666 step 37 as rPart3_s10

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3666 to 3741 step 37 as rPart3_s11

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3741 to 3816 step 37 as rPart3_s12

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3816 to 3891 step 37 as rPart3_s13

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3891 to 3966 step 37 as rPart3_s14

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 3966 to 4041 step 37 as rPart3_s15

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4041 to 4116 step 37 as rPart3_s16

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4116 to 4191 step 37 as rPart3_s17

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4191 to 4266 step 37 as rPart3_s18

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4266 to 4341 step 37 as rPart3_s19

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4341 to 4357 step 37 as rPart3_s20

theorem rPart3 : CertSideR3 pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 2916 4357 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s1 rPart3_s2) (CertSideR3.join rPart3_s3 rPart3_s4)) (CertSideR3.join (CertSideR3.join rPart3_s5 rPart3_s6) (CertSideR3.join rPart3_s7 rPart3_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart3_s9 rPart3_s10) (CertSideR3.join rPart3_s11 rPart3_s12)) (CertSideR3.join (CertSideR3.join rPart3_s13 rPart3_s14) (CertSideR3.join rPart3_s15 rPart3_s16)))) (CertSideR3.join (CertSideR3.join rPart3_s17 rPart3_s18) (CertSideR3.join rPart3_s19 rPart3_s20)))

end Collatz.RiseCapsR3.Cap22633.T040
