import Collatz.RiseCapsR3.Cap22633.T040Tab

namespace Collatz.RiseCapsR3.Cap22633.T040
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 0 to 110 step 37 as rPart1_s1

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 110 to 185 step 37 as rPart1_s2

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 185 to 260 step 37 as rPart1_s3

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 260 to 335 step 37 as rPart1_s4

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 335 to 410 step 37 as rPart1_s5

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 410 to 485 step 37 as rPart1_s6

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 485 to 560 step 37 as rPart1_s7

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 560 to 635 step 37 as rPart1_s8

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 635 to 710 step 37 as rPart1_s9

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 710 to 785 step 37 as rPart1_s10

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 785 to 860 step 37 as rPart1_s11

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 860 to 935 step 37 as rPart1_s12

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 935 to 1010 step 37 as rPart1_s13

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1010 to 1085 step 37 as rPart1_s14

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1085 to 1160 step 37 as rPart1_s15

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1160 to 1235 step 37 as rPart1_s16

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1235 to 1310 step 37 as rPart1_s17

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1310 to 1385 step 37 as rPart1_s18

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1385 to 1460 step 37 as rPart1_s19

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1460 to 1475 step 37 as rPart1_s20

theorem rPart1 : CertSideR3 pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 0 1475 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)))

end Collatz.RiseCapsR3.Cap22633.T040
