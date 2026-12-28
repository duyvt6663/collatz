import Collatz.RiseCapsR3.Cap22633.T040Tab
import Collatz.RiseCapsR3.Cap22633.T039R02

namespace Collatz.RiseCapsR3.Cap22633.T040
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1475 to 1550 step 37 as rPart2_s1

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1550 to 1625 step 37 as rPart2_s2

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1625 to 1700 step 37 as rPart2_s3

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1700 to 1775 step 37 as rPart2_s4

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1775 to 1850 step 37 as rPart2_s5

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1850 to 1925 step 37 as rPart2_s6

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 1925 to 2000 step 37 as rPart2_s7

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2000 to 2075 step 37 as rPart2_s8

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2075 to 2150 step 37 as rPart2_s9

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2150 to 2225 step 37 as rPart2_s10

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2225 to 2300 step 37 as rPart2_s11

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2300 to 2375 step 37 as rPart2_s12

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2375 to 2450 step 37 as rPart2_s13

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2450 to 2525 step 37 as rPart2_s14

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2525 to 2600 step 37 as rPart2_s15

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2600 to 2675 step 37 as rPart2_s16

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2675 to 2750 step 37 as rPart2_s17

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2750 to 2825 step 37 as rPart2_s18

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2825 to 2900 step 37 as rPart2_s19

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 2900 to 2916 step 37 as rPart2_s20

theorem rPart2 : CertSideR3 pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 1475 2916 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)))

end Collatz.RiseCapsR3.Cap22633.T040
