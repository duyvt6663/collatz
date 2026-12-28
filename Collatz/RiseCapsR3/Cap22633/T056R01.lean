import Collatz.RiseCapsR3.Cap22633.T056Tab
import Collatz.RiseCapsR3.Cap22633.T055R01

namespace Collatz.RiseCapsR3.Cap22633.T056
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 0 to 79 step 19 as rPart1_s1

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 79 to 112 step 13 as rPart1_s2

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 112 to 137 step 11 as rPart1_s3

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 137 to 158 step 9 as rPart1_s4

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 158 to 177 step 8 as rPart1_s5

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 177 to 194 step 7 as rPart1_s6

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 194 to 210 step 7 as rPart1_s7

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 210 to 224 step 6 as rPart1_s8

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 224 to 238 step 6 as rPart1_s9

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 238 to 251 step 6 as rPart1_s10

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 251 to 263 step 5 as rPart1_s11

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 263 to 275 step 5 as rPart1_s12

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 275 to 287 step 5 as rPart1_s13

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 287 to 299 step 5 as rPart1_s14

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 299 to 311 step 5 as rPart1_s15

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 311 to 323 step 5 as rPart1_s16

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 323 to 335 step 5 as rPart1_s17

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 335 to 347 step 5 as rPart1_s18

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 347 to 359 step 5 as rPart1_s19

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 359 to 371 step 5 as rPart1_s20

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 371 to 383 step 5 as rPart1_s21

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 383 to 395 step 5 as rPart1_s22

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 395 to 407 step 5 as rPart1_s23

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 407 to 419 step 5 as rPart1_s24

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 419 to 431 step 5 as rPart1_s25

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 431 to 443 step 5 as rPart1_s26

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 443 to 455 step 5 as rPart1_s27

r3SideRPart pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 from 455 to 462 step 5 as rPart1_s28

theorem rPart1 : CertSideR3 pt 22633 22660 1 1792 3839 false 1123 657 34 24 7303 5 0 462 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s1 rPart1_s2) (CertSideR3.join rPart1_s3 rPart1_s4)) (CertSideR3.join (CertSideR3.join rPart1_s5 rPart1_s6) (CertSideR3.join rPart1_s7 rPart1_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s9 rPart1_s10) (CertSideR3.join rPart1_s11 rPart1_s12)) (CertSideR3.join (CertSideR3.join rPart1_s13 rPart1_s14) (CertSideR3.join rPart1_s15 rPart1_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart1_s17 rPart1_s18) (CertSideR3.join rPart1_s19 rPart1_s20)) (CertSideR3.join (CertSideR3.join rPart1_s21 rPart1_s22) (CertSideR3.join rPart1_s23 rPart1_s24))) (CertSideR3.join (CertSideR3.join rPart1_s25 rPart1_s26) (CertSideR3.join rPart1_s27 rPart1_s28))))

end Collatz.RiseCapsR3.Cap22633.T056
