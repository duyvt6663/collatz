import Collatz.RiseCapsR3.Cap22633.T040Tab
import Collatz.RiseCapsR3.Cap22633.T039R04

namespace Collatz.RiseCapsR3.Cap22633.T040
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4357 to 4432 step 37 as rPart4_s1

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4432 to 4507 step 37 as rPart4_s2

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4507 to 4582 step 37 as rPart4_s3

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4582 to 4657 step 37 as rPart4_s4

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4657 to 4732 step 37 as rPart4_s5

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4732 to 4807 step 37 as rPart4_s6

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4807 to 4882 step 37 as rPart4_s7

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4882 to 4957 step 37 as rPart4_s8

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 4957 to 5032 step 37 as rPart4_s9

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5032 to 5107 step 37 as rPart4_s10

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5107 to 5182 step 37 as rPart4_s11

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5182 to 5257 step 37 as rPart4_s12

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5257 to 5332 step 37 as rPart4_s13

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5332 to 5407 step 37 as rPart4_s14

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5407 to 5482 step 37 as rPart4_s15

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5482 to 5557 step 37 as rPart4_s16

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5557 to 5632 step 37 as rPart4_s17

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5632 to 5707 step 37 as rPart4_s18

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5707 to 5782 step 37 as rPart4_s19

r3SideRPart pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 from 5782 to 5795 step 37 as rPart4_s20

theorem rPart4 : CertSideR3 pt 22633 22660 5248 64 383 false 3346 1958 34 22 17404 3 4357 5795 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s1 rPart4_s2) (CertSideR3.join rPart4_s3 rPart4_s4)) (CertSideR3.join (CertSideR3.join rPart4_s5 rPart4_s6) (CertSideR3.join rPart4_s7 rPart4_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart4_s9 rPart4_s10) (CertSideR3.join rPart4_s11 rPart4_s12)) (CertSideR3.join (CertSideR3.join rPart4_s13 rPart4_s14) (CertSideR3.join rPart4_s15 rPart4_s16)))) (CertSideR3.join (CertSideR3.join rPart4_s17 rPart4_s18) (CertSideR3.join rPart4_s19 rPart4_s20)))

end Collatz.RiseCapsR3.Cap22633.T040
