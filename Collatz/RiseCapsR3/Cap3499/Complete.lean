import Collatz.RiseCapsStaticR3
import Collatz.RiseCapsR3.Cap3499.T015R01
import Collatz.RiseCapsR3.Cap3499.T015R02
import Collatz.RiseCapsR3.Cap3499.T015R03
import Collatz.RiseCapsR3.Cap3499.Batch004
import Collatz.RiseCapsR3.Cap3499.Cutoffs01
import Collatz.RiseCapsR3.Cap3499.Cutoffs02
import Collatz.RiseCapsR3.Cap3499.Cutoffs03
import Collatz.RiseCapsR3.Cap3499.Cutoffs04
import Collatz.RiseCapsR3.Cap3499.Batch001
import Collatz.RiseCapsR3.Cap3499.Batch002
import Collatz.RiseCapsR3.Cap3499.Batch003
import Collatz.RiseCapsR3.Cap3499.T009Tab
import Collatz.RiseCapsR3.Cap3499.T009R01
import Collatz.RiseCapsR3.Cap3499.T009R02
import Collatz.RiseCapsR3.Cap3499.T010Tab
import Collatz.RiseCapsR3.Cap3499.T010R01
import Collatz.RiseCapsR3.Cap3499.T010R02
import Collatz.RiseCapsR3.Cap3499.T012Tab
import Collatz.RiseCapsR3.Cap3499.T012R01
import Collatz.RiseCapsR3.Cap3499.T012R02
import Collatz.RiseCapsR3.Cap3499.T012R03
import Collatz.RiseCapsR3.Cap3499.T014Tab
import Collatz.RiseCapsR3.Cap3499.T014R01
import Collatz.RiseCapsR3.Cap3499.T014R02
import Collatz.RiseCapsR3.Cap3499.T014R03
import Collatz.RiseCapsR3.Cap3499.T014R04
import Collatz.RiseCapsR3.Cap3499.T015Tab
import Collatz.RiseCapsR3.Cap3499.T015R04

namespace Collatz.RiseCapsR3.Cap3499
open Collatz.RiseCaps Collatz.RiseCapsStaticR3Kernel Collatz.RiseCapsStaticR3

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

private theorem sub_1_1_s1_g1 : ValidSubRect3 3499 3519 1 7 false 1 23 false 1 1 1 1774 2 1 15 1774 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T001.rSeg1 Collatz.RiseCapsR3.Cap3499.T001.lPart1

private theorem ssl_1_1_s1 : ValidSubRect3 3499 3519 1 7 false 1 23 false 1 1 1 3499 2 1 15 1774 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_1_s1_g1

private theorem sub_1_1_s2_g1 : ValidSubRect3 3499 3519 1 7 false 1 23 false 1 1 1 3499 2 1 1775 3517 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T002.rSeg1 Collatz.RiseCapsR3.Cap3499.T002.lPart1

private theorem ssl_1_1_s2 : ValidSubRect3 3499 3519 1 7 false 1 23 false 1 1 1 3499 2 1 1775 3517 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_1_s2_g1

private theorem sub_1_1_clamp : ValidSubRect3 3499 3519 1 7 false 1 23 false 1 1 2 15 1 1 15 15 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T003.rSeg1 Collatz.RiseCapsR3.Cap3499.T003.lPart1

private theorem rect_1_1 : ValidRect3 3499 3519 1 7 false 1 23 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3517) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_1_s1 ssl_1_1_s2) sub_1_1_clamp

private theorem ssl_1_2_s1 : ValidSubRect3 3499 3519 8 23 false 1 23 false 2 2 1 3499 3 1 15 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_2_s2_g1 : ValidSubRect3 3499 3519 8 23 false 1 23 false 2 2 1 3499 3 1 17 3510 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T004.rSeg1 Collatz.RiseCapsR3.Cap3499.T004.lPart1

private theorem ssl_1_2_s2 : ValidSubRect3 3499 3519 8 23 false 1 23 false 2 2 1 3499 3 1 17 3510 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_2_s2_g1

private theorem sub_1_2_clamp : ValidSubRect3 3499 3519 8 23 false 1 23 false 2 2 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_2 : ValidRect3 3499 3519 8 23 false 1 23 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3510) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_2_s1 ssl_1_2_s2) sub_1_2_clamp

private theorem ssl_1_3_s1 : ValidSubRect3 3499 3519 24 63 false 1 23 false 12 8 1 3499 13 1 15 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_3_s2_g1 : ValidSubRect3 3499 3519 24 63 false 1 23 false 12 8 1 3494 13 1 17 3494 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T005.rSeg1 Collatz.RiseCapsR3.Cap3499.T005.lPart1

private theorem ssl_1_3_s2 : ValidSubRect3 3499 3519 24 63 false 1 23 false 12 8 1 3499 13 1 17 3494 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_3_s2_g1

private theorem sub_1_3_clamp : ValidSubRect3 3499 3519 24 63 false 1 23 false 12 8 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_3 : ValidRect3 3499 3519 24 63 false 1 23 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3494) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_3_s1 ssl_1_3_s2) sub_1_3_clamp

private theorem ssl_1_4_s1 : ValidSubRect3 3499 3519 64 159 false 1 23 false 35 21 1 3499 36 1 15 18 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_4_s2_g1 : ValidSubRect3 3499 3519 64 159 false 1 23 false 35 21 1 3454 36 1 19 3454 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T006.rSeg1 Collatz.RiseCapsR3.Cap3499.T006.lPart1

private theorem ssl_1_4_s2 : ValidSubRect3 3499 3519 64 159 false 1 23 false 35 21 1 3499 36 1 19 3454 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_4_s2_g1

private theorem sub_1_4_clamp : ValidSubRect3 3499 3519 64 159 false 1 23 false 35 21 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_4 : ValidRect3 3499 3519 64 159 false 1 23 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3454) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_4_s1 ssl_1_4_s2) sub_1_4_clamp

private theorem ssl_1_5_s1 : ValidSubRect3 3499 3519 160 383 false 1 23 false 96 57 1 3499 97 1 15 18 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_5_s2_g1 : ValidSubRect3 3499 3519 160 383 false 1 23 false 96 57 1 3358 97 1 19 3358 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T007.rSeg1 Collatz.RiseCapsR3.Cap3499.T007.lPart1

private theorem ssl_1_5_s2 : ValidSubRect3 3499 3519 160 383 false 1 23 false 96 57 1 3499 97 1 19 3358 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_5_s2_g1

private theorem sub_1_5_clamp : ValidSubRect3 3499 3519 160 383 false 1 23 false 96 57 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_5 : ValidRect3 3499 3519 160 383 false 1 23 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3358) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_5_s1 ssl_1_5_s2) sub_1_5_clamp

private theorem ssl_1_6_s1 : ValidSubRect3 3499 3519 384 2687 false 1 23 false 235 138 1 3499 236 1 15 20 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_6_s2_g1 : ValidSubRect3 3499 3519 384 2687 false 1 23 false 235 138 1 3134 236 1 21 3134 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T008.rSeg1 Collatz.RiseCapsR3.Cap3499.T008.lPart1

private theorem ssl_1_6_s2 : ValidSubRect3 3499 3519 384 2687 false 1 23 false 235 138 1 3499 236 1 21 3134 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_6_s2_g1

private theorem sub_1_6_clamp : ValidSubRect3 3499 3519 384 2687 false 1 23 false 235 138 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_6 : ValidRect3 3499 3519 384 2687 false 1 23 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3134) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_6_s1 ssl_1_6_s2) sub_1_6_clamp

private theorem rect_1_7 : ValidRect3 3499 3519 2688 2688 true 1 23 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid1 : ValidRect3 3499 3519 1 1 true 1 23 false := (ValidRect3.joinL (L_mid := 8) (by decide) rect_1_1 (ValidRect3.joinL (L_mid := 24) (by decide) rect_1_2 (ValidRect3.joinL (L_mid := 64) (by decide) rect_1_3 (ValidRect3.joinL (L_mid := 160) (by decide) rect_1_4 (ValidRect3.joinL (L_mid := 384) (by decide) rect_1_5 (ValidRect3.joinL (L_mid := 2688) (by decide) rect_1_6 rect_1_7))))))

private theorem ssl_2_1_s1 : ValidSubRect3 3499 3519 1 63 false 24 159 false 10 6 1 3499 11 1 15 18 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_1_s2_g1 : ValidSubRect3 3499 3519 1 63 false 24 159 false 10 6 1 3499 11 1 19 3517 1 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join Collatz.RiseCapsR3.Cap3499.T009.rPart1 Collatz.RiseCapsR3.Cap3499.T009.rPart2) Collatz.RiseCapsR3.Cap3499.T009.lPart1

private theorem ssl_2_1_s2 : ValidSubRect3 3499 3519 1 63 false 24 159 false 10 6 1 3499 11 1 19 3517 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_1_s2_g1

private theorem sub_2_1_clamp : ValidSubRect3 3499 3519 1 63 false 24 159 false 10 6 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_1 : ValidRect3 3499 3519 1 63 false 24 159 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3517) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_2_1_s1 ssl_2_1_s2) sub_2_1_clamp

private theorem ssl_2_2_s1 : ValidSubRect3 3499 3519 64 383 false 24 159 false 48 29 1 3499 49 1 15 20 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_2_s2_g1 : ValidSubRect3 3499 3519 64 383 false 24 159 false 48 29 1 3454 49 1 21 3454 1 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join Collatz.RiseCapsR3.Cap3499.T010.rPart1 Collatz.RiseCapsR3.Cap3499.T010.rPart2) Collatz.RiseCapsR3.Cap3499.T010.lPart1

private theorem ssl_2_2_s2 : ValidSubRect3 3499 3519 64 383 false 24 159 false 48 29 1 3499 49 1 21 3454 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_2_s2_g1

private theorem sub_2_2_clamp : ValidSubRect3 3499 3519 64 383 false 24 159 false 48 29 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_2 : ValidRect3 3499 3519 64 383 false 24 159 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3454) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_2_2_s1 ssl_2_2_s2) sub_2_2_clamp

private theorem ssl_2_3_s1 : ValidSubRect3 3499 3519 384 2687 false 24 159 false 249 146 1 3499 250 1 15 21 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_3_s2_g1 : ValidSubRect3 3499 3519 384 2687 false 24 159 false 249 146 1 3134 250 1 22 3134 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T011.rSeg1 Collatz.RiseCapsR3.Cap3499.T011.lPart1

private theorem ssl_2_3_s2 : ValidSubRect3 3499 3519 384 2687 false 24 159 false 249 146 1 3499 250 1 22 3134 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_3_s2_g1

private theorem sub_2_3_clamp : ValidSubRect3 3499 3519 384 2687 false 24 159 false 249 146 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_3 : ValidRect3 3499 3519 384 2687 false 24 159 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3134) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_2_3_s1 ssl_2_3_s2) sub_2_3_clamp

private theorem rect_2_4 : ValidRect3 3499 3519 2688 2688 true 24 159 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid2 : ValidRect3 3499 3519 1 1 true 24 159 false := (ValidRect3.joinL (L_mid := 64) (by decide) rect_2_1 (ValidRect3.joinL (L_mid := 384) (by decide) rect_2_2 (ValidRect3.joinL (L_mid := 2688) (by decide) rect_2_3 rect_2_4)))

private theorem ssl_3_1_s1 : ValidSubRect3 3499 3519 1 1791 false 160 383 false 93 55 1 3499 94 1 15 21 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_1_s2_g1 : ValidSubRect3 3499 3519 1 1791 false 160 383 false 93 55 1 3499 94 1 22 3517 1 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap3499.T012.rPart1 Collatz.RiseCapsR3.Cap3499.T012.rPart2) Collatz.RiseCapsR3.Cap3499.T012.rPart3) Collatz.RiseCapsR3.Cap3499.T012.lPart1

private theorem ssl_3_1_s2 : ValidSubRect3 3499 3519 1 1791 false 160 383 false 93 55 1 3499 94 1 22 3517 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_1_s2_g1

private theorem sub_3_1_clamp : ValidSubRect3 3499 3519 1 1791 false 160 383 false 93 55 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_1 : ValidRect3 3499 3519 1 1791 false 160 383 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3517) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_3_1_s1 ssl_3_1_s2) sub_3_1_clamp

private theorem ssl_3_2_s1 : ValidSubRect3 3499 3519 1792 1792 true 160 383 false 180 106 1 3499 181 1 15 1064 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_2_s2_g1 : ValidSubRect3 3499 3519 1792 2453 false 160 383 false 180 106 1 1726 181 1 1065 1726 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap3499.T013.rSeg1 Collatz.RiseCapsR3.Cap3499.T013.lPart1

private theorem ssl_3_2_s2 : ValidSubRect3 3499 3519 1792 1792 true 160 383 false 180 106 1 3499 181 1 1065 1726 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_2_s2_g1

private theorem sub_3_2_clamp : ValidSubRect3 3499 3519 1792 1792 true 160 383 false 180 106 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_2 : ValidRect3 3499 3519 1792 1792 true 160 383 false :=
  validRect3_of_shifted (s_min := 15) (s_hi := 1726) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_3_2_s1 ssl_3_2_s2) sub_3_2_clamp

private theorem dBandValid3 : ValidRect3 3499 3519 1 1 true 160 383 false := (ValidRect3.joinL (L_mid := 1792) (by decide) rect_3_1 rect_3_2)

private theorem ssl_4_1_s1 : ValidSubRect3 3499 3519 1 2687 false 384 384 true 234 137 1 3499 235 1 15 21 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_4_1_s2_g1 : ValidSubRect3 3499 3519 1 2687 false 384 384 true 234 137 1 1493 235 1 22 1493 1 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap3499.T014.rPart1 Collatz.RiseCapsR3.Cap3499.T014.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap3499.T014.rPart3 Collatz.RiseCapsR3.Cap3499.T014.rPart4)) Collatz.RiseCapsR3.Cap3499.T014.lPart1

private theorem ssl_4_1_s2 : ValidSubRect3 3499 3519 1 2687 false 384 384 true 234 137 1 3499 235 1 22 1493 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_4_1_s2_g1

private theorem sub_4_1_s3_g1 : ValidSubRect3 3499 3519 1 2024 false 384 384 true 234 137 1 3499 235 1 1494 3517 1 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap3499.T015.rPart1 Collatz.RiseCapsR3.Cap3499.T015.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap3499.T015.rPart3 Collatz.RiseCapsR3.Cap3499.T015.rPart4)) Collatz.RiseCapsR3.Cap3499.T015.lPart1

private theorem ssl_4_1_s3 : ValidSubRect3 3499 3519 1 2687 false 384 384 true 234 137 1 3499 235 1 1494 3517 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_4_1_s3_g1

private theorem sub_4_1_clamp : ValidSubRect3 3499 3519 1 2687 false 384 384 true 234 137 2 15 1 1 15 15 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_4_1 : ValidRect3 3499 3519 1 2687 false 384 384 true :=
  validRect3_of_shifted (s_min := 15) (s_hi := 3517) (by decide) (by decide) (ValidSubRect3.joinS (by decide) (ValidSubRect3.joinS (by decide) ssl_4_1_s1 ssl_4_1_s2) ssl_4_1_s3) sub_4_1_clamp

private theorem rect_4_2 : ValidRect3 3499 3519 2688 2688 true 384 384 true :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid4 : ValidRect3 3499 3519 1 1 true 384 384 true := (ValidRect3.joinL (L_mid := 2688) (by decide) rect_4_1 rect_4_2)

private theorem allCutoffs : CertCutoffRange3 3499 3519 0 3499 := (CertCutoffRange3.join (CertCutoffRange3.join Collatz.RiseCapsR3.Cap3499.cutPart1 Collatz.RiseCapsR3.Cap3499.cutPart2) (CertCutoffRange3.join Collatz.RiseCapsR3.Cap3499.cutPart3 Collatz.RiseCapsR3.Cap3499.cutPart4))

private theorem allRects : ValidRect3 3499 3519 1 1 true 1 1 true := (ValidRect3.joinD (D_mid := 24) (by decide) dBandValid1 (ValidRect3.joinD (D_mid := 160) (by decide) dBandValid2 (ValidRect3.joinD (D_mid := 384) (by decide) dBandValid3 dBandValid4)))

theorem valid : RiseCap.Valid 3 3499 3519 :=
  validR3_of_cutoffs_and_rect allCutoffs allRects

end Collatz.RiseCapsR3.Cap3499
