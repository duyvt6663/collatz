import Collatz.RiseCapsR3.Cap22633.T062Tab
import Collatz.RiseCapsR3.Cap22633.T061R03

namespace Collatz.RiseCapsR3.Cap22633.T062
open Collatz.RiseCapsStaticR3Kernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 251 to 263 step 5 as rPart2_s1

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 263 to 275 step 5 as rPart2_s2

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 275 to 287 step 5 as rPart2_s3

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 287 to 299 step 5 as rPart2_s4

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 299 to 311 step 5 as rPart2_s5

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 311 to 323 step 5 as rPart2_s6

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 323 to 335 step 5 as rPart2_s7

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 335 to 347 step 5 as rPart2_s8

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 347 to 359 step 5 as rPart2_s9

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 359 to 371 step 5 as rPart2_s10

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 371 to 383 step 5 as rPart2_s11

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 383 to 395 step 5 as rPart2_s12

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 395 to 407 step 5 as rPart2_s13

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 407 to 419 step 5 as rPart2_s14

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 419 to 431 step 5 as rPart2_s15

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 431 to 443 step 5 as rPart2_s16

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 443 to 455 step 5 as rPart2_s17

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 455 to 467 step 5 as rPart2_s18

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 467 to 479 step 5 as rPart2_s19

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 479 to 491 step 5 as rPart2_s20

r3SideRPart pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 from 491 to 502 step 5 as rPart2_s21

theorem rPart2 : CertSideR3 pt 22633 22660 3840 1792 3839 false 3544 2074 34 9811 18812 9 251 502 :=
  (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s1 rPart2_s2) (CertSideR3.join rPart2_s3 rPart2_s4)) (CertSideR3.join (CertSideR3.join rPart2_s5 rPart2_s6) (CertSideR3.join rPart2_s7 rPart2_s8))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s9 rPart2_s10) (CertSideR3.join rPart2_s11 rPart2_s12)) (CertSideR3.join (CertSideR3.join rPart2_s13 rPart2_s14) (CertSideR3.join rPart2_s15 rPart2_s16)))) (CertSideR3.join (CertSideR3.join (CertSideR3.join rPart2_s17 rPart2_s18) (CertSideR3.join rPart2_s19 rPart2_s20)) rPart2_s21))

end Collatz.RiseCapsR3.Cap22633.T062
