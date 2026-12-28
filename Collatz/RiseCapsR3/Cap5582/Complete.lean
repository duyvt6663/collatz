import Collatz.RiseCapsStaticR3
import Collatz.RiseCapsStaticR3Split
import Collatz.RiseCapsR3.Cap5582.AuxR2
import Collatz.RiseCapsR3.Cap5582.T021R01
import Collatz.RiseCapsR3.Cap5582.T021R02
import Collatz.RiseCapsR3.Cap5582.T021R03
import Collatz.RiseCapsR3.Cap5582.Batch008
import Collatz.RiseCapsR3.Cap5582.Cutoffs01
import Collatz.RiseCapsR3.Cap5582.Cutoffs02
import Collatz.RiseCapsR3.Cap5582.Cutoffs03
import Collatz.RiseCapsR3.Cap5582.Cutoffs04
import Collatz.RiseCapsR3.Cap5582.Batch001
import Collatz.RiseCapsR3.Cap5582.Batch002
import Collatz.RiseCapsR3.Cap5582.Batch003
import Collatz.RiseCapsR3.Cap5582.Batch004
import Collatz.RiseCapsR3.Cap5582.Batch005
import Collatz.RiseCapsR3.Cap5582.Batch006
import Collatz.RiseCapsR3.Cap5582.T016Tab
import Collatz.RiseCapsR3.Cap5582.T016R01
import Collatz.RiseCapsR3.Cap5582.T016R02
import Collatz.RiseCapsR3.Cap5582.T016R03
import Collatz.RiseCapsR3.Cap5582.T017Tab
import Collatz.RiseCapsR3.Cap5582.T017R01
import Collatz.RiseCapsR3.Cap5582.T017R02
import Collatz.RiseCapsR3.Cap5582.T017R03
import Collatz.RiseCapsR3.Cap5582.T018Tab
import Collatz.RiseCapsR3.Cap5582.T018R01
import Collatz.RiseCapsR3.Cap5582.T018R02
import Collatz.RiseCapsR3.Cap5582.T018R03
import Collatz.RiseCapsR3.Cap5582.T019Tab
import Collatz.RiseCapsR3.Cap5582.T019R01
import Collatz.RiseCapsR3.Cap5582.T019R02
import Collatz.RiseCapsR3.Cap5582.Batch007
import Collatz.RiseCapsR3.Cap5582.T021Tab
import Collatz.RiseCapsR3.Cap5582.T021R04

namespace Collatz.RiseCapsR3.Cap5582
open Collatz.RiseCaps Collatz.RiseCapsStaticR3Kernel Collatz.RiseCapsStaticR3

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

private theorem sub_1_1_s1_g1 : ValidSubRect3 5582 5604 1 7 false 1 23 false 1 1 1 2815 2 1 16 2815 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T001.rSeg1 Collatz.RiseCapsR3.Cap5582.T001.lPart1

private theorem ssl_1_1_s1 : ValidSubRect3 5582 5604 1 7 false 1 23 false 1 1 1 5582 2 1 16 2815 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_1_s1_g1

private theorem sub_1_1_s2_g1 : ValidSubRect3 5582 5604 1 7 false 1 23 false 1 1 1 5582 2 1 2816 5600 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T002.rSeg1 Collatz.RiseCapsR3.Cap5582.T002.lPart1

private theorem ssl_1_1_s2 : ValidSubRect3 5582 5604 1 7 false 1 23 false 1 1 1 5582 2 1 2816 5600 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_1_s2_g1

private theorem sub_1_1_clamp : ValidSubRect3 5582 5604 1 7 false 1 23 false 1 1 2 16 1 1 16 16 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T003.rSeg1 Collatz.RiseCapsR3.Cap5582.T003.lPart1

private theorem rect_1_1 : ValidRect3 5582 5604 1 7 false 1 23 false :=
  validRect3_of_shifted (s_min := 16) (s_hi := 5600) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_1_s1 ssl_1_1_s2) sub_1_1_clamp

private theorem ssl_1_2_s1 : ValidSubRect3 5582 5604 8 23 false 1 23 false 3 2 1 5582 4 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_2_s2_g1 : ValidSubRect3 5582 5604 8 23 false 1 23 false 3 2 1 5582 4 1 17 5593 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T004.rSeg1 Collatz.RiseCapsR3.Cap5582.T004.lPart1

private theorem ssl_1_2_s2 : ValidSubRect3 5582 5604 8 23 false 1 23 false 3 2 1 5582 4 1 17 5593 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_2_s2_g1

private theorem sub_1_2_clamp : ValidSubRect3 5582 5604 8 23 false 1 23 false 3 2 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_2 : ValidRect3 5582 5604 8 23 false 1 23 false :=
  validRect3_of_shifted (s_min := 16) (s_hi := 5593) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_2_s1 ssl_1_2_s2) sub_1_2_clamp

private theorem ssl_1_3_s1 : ValidSubRect3 5582 5604 24 63 false 1 23 false 11 7 1 5582 12 1 16 18 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_3_s2_g1 : ValidSubRect3 5582 5604 24 63 false 1 23 false 11 7 1 5577 12 1 19 5577 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T005.rSeg1 Collatz.RiseCapsR3.Cap5582.T005.lPart1

private theorem ssl_1_3_s2 : ValidSubRect3 5582 5604 24 63 false 1 23 false 11 7 1 5582 12 1 19 5577 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_3_s2_g1

private theorem sub_1_3_clamp : ValidSubRect3 5582 5604 24 63 false 1 23 false 11 7 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_3 : ValidRect3 5582 5604 24 63 false 1 23 false :=
  validRect3_of_shifted (s_min := 16) (s_hi := 5577) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_3_s1 ssl_1_3_s2) sub_1_3_clamp

private theorem ssl_1_4_s1 : ValidSubRect3 5582 5604 64 159 false 1 23 false 37 22 1 5582 38 1 16 17 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_4_s2_g1 : ValidSubRect3 5582 5604 64 159 false 1 23 false 37 22 1 5537 38 1 18 5537 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T006.rSeg1 Collatz.RiseCapsR3.Cap5582.T006.lPart1

private theorem ssl_1_4_s2 : ValidSubRect3 5582 5604 64 159 false 1 23 false 37 22 1 5582 38 1 18 5537 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_4_s2_g1

private theorem sub_1_4_clamp : ValidSubRect3 5582 5604 64 159 false 1 23 false 37 22 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_4 : ValidRect3 5582 5604 64 159 false 1 23 false :=
  validRect3_of_shifted (s_min := 16) (s_hi := 5537) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_4_s1 ssl_1_4_s2) sub_1_4_clamp

private theorem ssl_1_5_s1 : ValidSubRect3 5582 5604 160 383 false 1 23 false 95 56 1 5582 96 1 16 20 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_5_s2_g1 : ValidSubRect3 5582 5604 160 383 false 1 23 false 95 56 1 5441 96 1 21 5441 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T007.rSeg1 Collatz.RiseCapsR3.Cap5582.T007.lPart1

private theorem ssl_1_5_s2 : ValidSubRect3 5582 5604 160 383 false 1 23 false 95 56 1 5582 96 1 21 5441 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_5_s2_g1

private theorem sub_1_5_clamp : ValidSubRect3 5582 5604 160 383 false 1 23 false 95 56 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_5 : ValidRect3 5582 5604 160 383 false 1 23 false :=
  validRect3_of_shifted (s_min := 16) (s_hi := 5441) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_5_s1 ssl_1_5_s2) sub_1_5_clamp

private theorem ssl_1_6_s1 : ValidSubRect3 5582 5604 384 895 false 1 23 false 237 139 1 5582 238 1 16 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_6_s2_g1 : ValidSubRect3 5582 5604 384 895 false 1 23 false 237 139 1 5217 238 1 20 5217 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T008.rSeg1 Collatz.RiseCapsR3.Cap5582.T008.lPart1

private theorem ssl_1_6_s2 : ValidSubRect3 5582 5604 384 895 false 1 23 false 237 139 1 5582 238 1 20 5217 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_6_s2_g1

private theorem sub_1_6_clamp : ValidSubRect3 5582 5604 384 895 false 1 23 false 237 139 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_6 : ValidRect3 5582 5604 384 895 false 1 23 false :=
  validRect3_of_shifted (s_min := 16) (s_hi := 5217) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_6_s1 ssl_1_6_s2) sub_1_6_clamp

private theorem ssl_1_7_s1 : ValidSubRect3 5582 5604 896 3839 false 1 23 false 559 327 1 5582 560 1 16 20 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_7_s2_g1 : ValidSubRect3 5582 5604 896 3839 false 1 23 false 559 327 1 4705 560 1 21 4705 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T009.rSeg1 Collatz.RiseCapsR3.Cap5582.T009.lPart1

private theorem ssl_1_7_s2 : ValidSubRect3 5582 5604 896 3839 false 1 23 false 559 327 1 5582 560 1 21 4705 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_7_s2_g1

private theorem sub_1_7_clamp : ValidSubRect3 5582 5604 896 3839 false 1 23 false 559 327 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_7 : ValidRect3 5582 5604 896 3839 false 1 23 false :=
  validRect3_of_shifted (s_min := 16) (s_hi := 4705) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_7_s1 ssl_1_7_s2) sub_1_7_clamp

private theorem rect_1_8 : ValidRect3 5582 5604 3840 3840 true 1 23 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid1 : ValidRect3 5582 5604 1 1 true 1 23 false := (ValidRect3.joinL (L_mid := 8) (by decide) rect_1_1 (ValidRect3.joinL (L_mid := 24) (by decide) rect_1_2 (ValidRect3.joinL (L_mid := 64) (by decide) rect_1_3 (ValidRect3.joinL (L_mid := 160) (by decide) rect_1_4 (ValidRect3.joinL (L_mid := 384) (by decide) rect_1_5 (ValidRect3.joinL (L_mid := 896) (by decide) rect_1_6 (ValidRect3.joinL (L_mid := 3840) (by decide) rect_1_7 rect_1_8)))))))

private theorem ssl_2_1_s1 : ValidSubRect3 5582 5604 1 23 false 24 159 false 10 6 1 5582 10 2 16 19 2 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_1_s2_g1 : ValidSubRect3 5582 5604 1 23 false 24 159 false 10 6 1 5582 10 2 20 5600 2 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T010.rSeg1 Collatz.RiseCapsR3.Cap5582.T010.lPart1

private theorem ssl_2_1_s2 : ValidSubRect3 5582 5604 1 23 false 24 159 false 10 6 1 5582 10 2 20 5600 2 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_1_s2_g1

private theorem sub_2_1_clamp : ValidSubRect3 5582 5604 1 23 false 24 159 false 10 6 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_1 : ValidRect3 5582 5604 1 23 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5600) (M := 5) (K := 2) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5584_5600) (ValidSubRect3.joinS (by decide) ssl_2_1_s1 ssl_2_1_s2) sub_2_1_clamp

private theorem ssl_2_2_s1 : ValidSubRect3 5582 5604 24 63 false 24 159 false 25 15 1 5582 24 3 16 18 3 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_2_s2_g1 : ValidSubRect3 5582 5604 24 63 false 24 159 false 25 15 1 5577 24 3 19 5577 3 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T011.rSeg1 Collatz.RiseCapsR3.Cap5582.T011.lPart1

private theorem ssl_2_2_s2 : ValidSubRect3 5582 5604 24 63 false 24 159 false 25 15 1 5582 24 3 19 5577 3 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_2_s2_g1

private theorem sub_2_2_clamp : ValidSubRect3 5582 5604 24 63 false 24 159 false 25 15 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_2 : ValidRect3 5582 5604 24 63 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5577) (M := 8) (K := 3) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5584_5600) (ValidSubRect3.joinS (by decide) ssl_2_2_s1 ssl_2_2_s2) sub_2_2_clamp

private theorem ssl_2_3_s1 : ValidSubRect3 5582 5604 64 159 false 24 159 false 48 29 1 5582 48 2 16 21 2 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_3_s2_g1 : ValidSubRect3 5582 5604 64 159 false 24 159 false 48 29 1 5537 48 2 22 5537 2 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T012.rSeg1 Collatz.RiseCapsR3.Cap5582.T012.lPart1

private theorem ssl_2_3_s2 : ValidSubRect3 5582 5604 64 159 false 24 159 false 48 29 1 5582 48 2 22 5537 2 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_3_s2_g1

private theorem sub_2_3_clamp : ValidSubRect3 5582 5604 64 159 false 24 159 false 48 29 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_3 : ValidRect3 5582 5604 64 159 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5537) (M := 24) (K := 2) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5584_5600) (ValidSubRect3.joinS (by decide) ssl_2_3_s1 ssl_2_3_s2) sub_2_3_clamp

private theorem ssl_2_4_s1 : ValidSubRect3 5582 5604 160 383 false 24 159 false 110 65 1 5582 110 2 16 19 2 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_4_s2_g1 : ValidSubRect3 5582 5604 160 383 false 24 159 false 110 65 1 5441 110 2 20 5441 2 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T013.rSeg1 Collatz.RiseCapsR3.Cap5582.T013.lPart1

private theorem ssl_2_4_s2 : ValidSubRect3 5582 5604 160 383 false 24 159 false 110 65 1 5582 110 2 20 5441 2 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_4_s2_g1

private theorem sub_2_4_clamp : ValidSubRect3 5582 5604 160 383 false 24 159 false 110 65 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_4 : ValidRect3 5582 5604 160 383 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5441) (M := 55) (K := 2) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5584_5600) (ValidSubRect3.joinS (by decide) ssl_2_4_s1 ssl_2_4_s2) sub_2_4_clamp

private theorem ssl_2_5_s1 : ValidSubRect3 5582 5604 384 895 false 24 159 false 250 147 1 5582 250 2 16 21 2 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_5_s2_g1 : ValidSubRect3 5582 5604 384 895 false 24 159 false 250 147 1 5217 250 2 22 5217 2 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T014.rSeg1 Collatz.RiseCapsR3.Cap5582.T014.lPart1

private theorem ssl_2_5_s2 : ValidSubRect3 5582 5604 384 895 false 24 159 false 250 147 1 5582 250 2 22 5217 2 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_5_s2_g1

private theorem sub_2_5_clamp : ValidSubRect3 5582 5604 384 895 false 24 159 false 250 147 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_5 : ValidRect3 5582 5604 384 895 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5217) (M := 125) (K := 2) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5584_5600) (ValidSubRect3.joinS (by decide) ssl_2_5_s1 ssl_2_5_s2) sub_2_5_clamp

private theorem ssl_2_6_s1 : ValidSubRect3 5582 5604 896 3839 false 24 159 false 572 335 1 5582 572 2 16 21 2 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_6_s2_g1 : ValidSubRect3 5582 5604 896 3839 false 24 159 false 572 335 1 4705 572 2 22 4705 2 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T015.rSeg1 Collatz.RiseCapsR3.Cap5582.T015.lPart1

private theorem ssl_2_6_s2 : ValidSubRect3 5582 5604 896 3839 false 24 159 false 572 335 1 5582 572 2 22 4705 2 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_6_s2_g1

private theorem sub_2_6_clamp : ValidSubRect3 5582 5604 896 3839 false 24 159 false 572 335 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_6 : ValidRect3 5582 5604 896 3839 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 4705) (M := 286) (K := 2) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5584_5600) (ValidSubRect3.joinS (by decide) ssl_2_6_s1 ssl_2_6_s2) sub_2_6_clamp

private theorem rect_2_7 : ValidRect3 5582 5604 3840 3840 true 24 159 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid2 : ValidRect3 5582 5604 1 1 true 24 159 false := (ValidRect3.joinL (L_mid := 24) (by decide) rect_2_1 (ValidRect3.joinL (L_mid := 64) (by decide) rect_2_2 (ValidRect3.joinL (L_mid := 160) (by decide) rect_2_3 (ValidRect3.joinL (L_mid := 384) (by decide) rect_2_4 (ValidRect3.joinL (L_mid := 896) (by decide) rect_2_5 (ValidRect3.joinL (L_mid := 3840) (by decide) rect_2_6 rect_2_7))))))

private theorem ssl_3_1_s1 : ValidSubRect3 5582 5604 1 159 false 160 895 false 93 55 1 5582 90 5 16 20 5 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_1_s2_g1 : ValidSubRect3 5582 5604 1 159 false 160 895 false 93 55 1 5582 90 5 21 5600 5 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T016.rPart1 Collatz.RiseCapsR3.Cap5582.T016.rPart2) Collatz.RiseCapsR3.Cap5582.T016.rPart3) Collatz.RiseCapsR3.Cap5582.T016.lPart1

private theorem ssl_3_1_s2 : ValidSubRect3 5582 5604 1 159 false 160 895 false 93 55 1 5582 90 5 21 5600 5 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_1_s2_g1

private theorem sub_3_1_clamp : ValidSubRect3 5582 5604 1 159 false 160 895 false 93 55 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_1 : ValidRect3 5582 5604 1 159 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5600) (M := 18) (K := 5) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5584_5600) (ValidSubRect3.joinS (by decide) ssl_3_1_s1 ssl_3_1_s2) sub_3_1_clamp

private theorem sub_3_2_s1_g1 : ValidSubRect3 5582 5604 160 383 false 160 895 false 194 114 1 5441 189 7 16 5441 7 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T017.rPart1 Collatz.RiseCapsR3.Cap5582.T017.rPart2) Collatz.RiseCapsR3.Cap5582.T017.rPart3) Collatz.RiseCapsR3.Cap5582.T017.lPart1

private theorem ssl_3_2_s1 : ValidSubRect3 5582 5604 160 383 false 160 895 false 194 114 1 5582 189 7 16 5441 7 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_2_s1_g1

private theorem sub_3_2_clamp : ValidSubRect3 5582 5604 160 383 false 160 895 false 194 114 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_2 : ValidRect3 5582 5604 160 383 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5441) (M := 27) (K := 7) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5568_5587) ssl_3_2_s1 sub_3_2_clamp

private theorem ssl_3_3_s1 : ValidSubRect3 5582 5604 384 895 false 160 895 false 334 196 1 5582 329 7 16 22 7 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_3_s2_g1 : ValidSubRect3 5582 5604 384 895 false 160 895 false 334 196 1 5217 329 7 23 5217 7 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T018.rPart1 Collatz.RiseCapsR3.Cap5582.T018.rPart2) Collatz.RiseCapsR3.Cap5582.T018.rPart3) Collatz.RiseCapsR3.Cap5582.T018.lPart1

private theorem ssl_3_3_s2 : ValidSubRect3 5582 5604 384 895 false 160 895 false 334 196 1 5582 329 7 23 5217 7 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_3_s2_g1

private theorem sub_3_3_clamp : ValidSubRect3 5582 5604 384 895 false 160 895 false 334 196 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_3 : ValidRect3 5582 5604 384 895 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5217) (M := 47) (K := 7) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5568_5587) (ValidSubRect3.joinS (by decide) ssl_3_3_s1 ssl_3_3_s2) sub_3_3_clamp

private theorem ssl_3_4_s1 : ValidSubRect3 5582 5604 896 1791 false 160 895 false 656 384 1 5582 651 7 16 22 7 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_4_s2_g1 : ValidSubRect3 5582 5604 896 1791 false 160 895 false 656 384 1 4705 651 7 23 4705 7 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T019.rPart1 Collatz.RiseCapsR3.Cap5582.T019.rPart2) Collatz.RiseCapsR3.Cap5582.T019.lPart1

private theorem ssl_3_4_s2 : ValidSubRect3 5582 5604 896 1791 false 160 895 false 656 384 1 5582 651 7 23 4705 7 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_4_s2_g1

private theorem sub_3_4_clamp : ValidSubRect3 5582 5604 896 1791 false 160 895 false 656 384 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_4 : ValidRect3 5582 5604 896 1791 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 4705) (M := 93) (K := 7) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5568_5587) (ValidSubRect3.joinS (by decide) ssl_3_4_s1 ssl_3_4_s2) sub_3_4_clamp

private theorem ssl_3_5_s1 : ValidSubRect3 5582 5604 1792 3839 false 160 895 false 1223 716 1 5582 1218 7 16 22 7 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_5_s2_g1 : ValidSubRect3 5582 5604 1792 3839 false 160 895 false 1223 716 1 3809 1218 7 23 3809 7 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T020.rSeg1 Collatz.RiseCapsR3.Cap5582.T020.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T020.rSeg1 Collatz.RiseCapsR3.Cap5582.T020.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T020.rSeg1 Collatz.RiseCapsR3.Cap5582.T020.lPart1_r2
    | 3, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T020.rSeg1 Collatz.RiseCapsR3.Cap5582.T020.lPart1_r3
    | 4, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T020.rSeg1 Collatz.RiseCapsR3.Cap5582.T020.lPart1_r4
    | 5, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T020.rSeg1 Collatz.RiseCapsR3.Cap5582.T020.lPart1_r5
    | 6, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T020.rSeg1 Collatz.RiseCapsR3.Cap5582.T020.lPart1_r6
    | r + 7, h => absurd h (by omega))

private theorem ssl_3_5_s2 : ValidSubRect3 5582 5604 1792 3839 false 160 895 false 1223 716 1 5582 1218 7 23 3809 7 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_5_s2_g1

private theorem sub_3_5_clamp : ValidSubRect3 5582 5604 1792 3839 false 160 895 false 1223 716 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_5 : ValidRect3 5582 5604 1792 3839 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 3809) (M := 174) (K := 7) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5568_5587) (ValidSubRect3.joinS (by decide) ssl_3_5_s1 ssl_3_5_s2) sub_3_5_clamp

private theorem rect_3_6 : ValidRect3 5582 5604 3840 3840 true 160 895 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid3 : ValidRect3 5582 5604 1 1 true 160 895 false := (ValidRect3.joinL (L_mid := 160) (by decide) rect_3_1 (ValidRect3.joinL (L_mid := 384) (by decide) rect_3_2 (ValidRect3.joinL (L_mid := 896) (by decide) rect_3_3 (ValidRect3.joinL (L_mid := 1792) (by decide) rect_3_4 (ValidRect3.joinL (L_mid := 3840) (by decide) rect_3_5 rect_3_6)))))

private theorem ssl_4_1_s1 : ValidSubRect3 5582 5604 1 2687 false 896 896 true 558 327 1 5582 555 5 16 20 5 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_4_1_s2_g1 : ValidSubRect3 5582 5604 1 2687 false 896 896 true 558 327 1 5582 555 5 21 5600 5 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart1 Collatz.RiseCapsR3.Cap5582.T021.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart3 Collatz.RiseCapsR3.Cap5582.T021.rPart4)) Collatz.RiseCapsR3.Cap5582.T021.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart1 Collatz.RiseCapsR3.Cap5582.T021.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart3 Collatz.RiseCapsR3.Cap5582.T021.rPart4)) Collatz.RiseCapsR3.Cap5582.T021.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart1 Collatz.RiseCapsR3.Cap5582.T021.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart3 Collatz.RiseCapsR3.Cap5582.T021.rPart4)) Collatz.RiseCapsR3.Cap5582.T021.lPart1_r2
    | 3, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart1 Collatz.RiseCapsR3.Cap5582.T021.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart3 Collatz.RiseCapsR3.Cap5582.T021.rPart4)) Collatz.RiseCapsR3.Cap5582.T021.lPart1_r3
    | 4, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart1 Collatz.RiseCapsR3.Cap5582.T021.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap5582.T021.rPart3 Collatz.RiseCapsR3.Cap5582.T021.rPart4)) Collatz.RiseCapsR3.Cap5582.T021.lPart1_r4
    | r + 5, h => absurd h (by omega))

private theorem ssl_4_1_s2 : ValidSubRect3 5582 5604 1 2687 false 896 896 true 558 327 1 5582 555 5 21 5600 5 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_4_1_s2_g1

private theorem sub_4_1_clamp : ValidSubRect3 5582 5604 1 2687 false 896 896 true 558 327 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_4_1 : ValidRect3 5582 5604 1 2687 false 896 896 true :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 5600) (M := 111) (K := 5) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5584_5600) (ValidSubRect3.joinS (by decide) ssl_4_1_s1 ssl_4_1_s2) sub_4_1_clamp

private theorem ssl_4_2_s1 : ValidSubRect3 5582 5604 2688 3839 false 896 896 true 1298 760 1 5582 1290 10 16 975 10 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_4_2_s2_g1 : ValidSubRect3 5582 5604 2688 3839 false 896 896 true 1298 760 1 2913 1290 10 976 2913 10 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r2
    | 3, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r3
    | 4, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r4
    | 5, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r5
    | 6, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r6
    | 7, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r7
    | 8, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r8
    | 9, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap5582.T022.rSeg1 Collatz.RiseCapsR3.Cap5582.T022.lPart1_r9
    | r + 10, h => absurd h (by omega))

private theorem ssl_4_2_s2 : ValidSubRect3 5582 5604 2688 3839 false 896 896 true 1298 760 1 5582 1290 10 976 2913 10 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_4_2_s2_g1

private theorem sub_4_2_clamp : ValidSubRect3 5582 5604 2688 3839 false 896 896 true 1298 760 2 16 1 1 16 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_4_2 : ValidRect3 5582 5604 2688 3839 false 896 896 true :=
  validRect3_of_dual_shifted (s_min := 16) (s_hi := 2913) (M := 129) (K := 10) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap5582.auxR2_5568_5587) (ValidSubRect3.joinS (by decide) ssl_4_2_s1 ssl_4_2_s2) sub_4_2_clamp

private theorem rect_4_3 : ValidRect3 5582 5604 3840 3840 true 896 896 true :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid4 : ValidRect3 5582 5604 1 1 true 896 896 true := (ValidRect3.joinL (L_mid := 2688) (by decide) rect_4_1 (ValidRect3.joinL (L_mid := 3840) (by decide) rect_4_2 rect_4_3))

private theorem allCutoffs : CertCutoffRange3 5582 5604 0 5582 := (CertCutoffRange3.join (CertCutoffRange3.join Collatz.RiseCapsR3.Cap5582.cutPart1 Collatz.RiseCapsR3.Cap5582.cutPart2) (CertCutoffRange3.join Collatz.RiseCapsR3.Cap5582.cutPart3 Collatz.RiseCapsR3.Cap5582.cutPart4))

private theorem allRects : ValidRect3 5582 5604 1 1 true 1 1 true := (ValidRect3.joinD (D_mid := 24) (by decide) dBandValid1 (ValidRect3.joinD (D_mid := 160) (by decide) dBandValid2 (ValidRect3.joinD (D_mid := 896) (by decide) dBandValid3 dBandValid4)))

theorem valid : RiseCap.Valid 3 5582 5604 :=
  validR3_of_cutoffs_and_rect allCutoffs allRects

end Collatz.RiseCapsR3.Cap5582
