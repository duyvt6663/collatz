import Collatz.RiseCapsR3.Cap22633.T059Tab

namespace Collatz.RiseCapsR3.Cap22633.T059
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 0 to 63 step 15 as rPart1_s1

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 63 to 89 step 10 as rPart1_s2

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 89 to 109 step 8 as rPart1_s3

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 109 to 126 step 7 as rPart1_s4

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 126 to 141 step 6 as rPart1_s5

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 141 to 154 step 6 as rPart1_s6

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 154 to 166 step 5 as rPart1_s7

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 166 to 178 step 5 as rPart1_s8

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 178 to 190 step 5 as rPart1_s9

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 190 to 202 step 5 as rPart1_s10

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 202 to 214 step 5 as rPart1_s11

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 214 to 226 step 5 as rPart1_s12

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 226 to 238 step 5 as rPart1_s13

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 238 to 250 step 5 as rPart1_s14

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 250 to 262 step 5 as rPart1_s15

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 262 to 274 step 5 as rPart1_s16

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 274 to 286 step 5 as rPart1_s17

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 286 to 298 step 5 as rPart1_s18

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 298 to 310 step 5 as rPart1_s19

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 310 to 322 step 5 as rPart1_s20

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 322 to 334 step 5 as rPart1_s21

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 334 to 346 step 5 as rPart1_s22

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 346 to 358 step 5 as rPart1_s23

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 358 to 370 step 5 as rPart1_s24

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 370 to 382 step 5 as rPart1_s25

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 382 to 394 step 5 as rPart1_s26

r3SideRPart pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 from 394 to 398 step 5 as rPart1_s27

theorem rPart1 : CertSideR3 pt 22633 22660 1792 1792 3839 false 2254 1319 34 19 10770 8 0 398 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)) (CertSideR3.join (CertSideR3.join rPart1_s21 rPart1_s22) (CertSideR3.join rPart1_s23 rPart1_s24))) (CertSideR3.join (CertSideR3.join rPart1_s25 rPart1_s26) rPart1_s27)))

end Collatz.RiseCapsR3.Cap22633.T059
