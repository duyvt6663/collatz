import Collatz.RiseCapsStaticR3
import Collatz.RiseCapsR3.Cap2228.Batch003
import Collatz.RiseCapsR3.Cap2228.Batch004
import Collatz.RiseCapsR3.Cap2228.T011R03
import Collatz.RiseCapsR3.Cap2228.T011R04
import Collatz.RiseCapsR3.Cap2228.Cutoffs01
import Collatz.RiseCapsR3.Cap2228.Cutoffs02
import Collatz.RiseCapsR3.Cap2228.Cutoffs03
import Collatz.RiseCapsR3.Cap2228.Batch001
import Collatz.RiseCapsR3.Cap2228.Batch002
import Collatz.RiseCapsR3.Cap2228.T011Tab
import Collatz.RiseCapsR3.Cap2228.T011R01
import Collatz.RiseCapsR3.Cap2228.T011R02

namespace Collatz.RiseCapsR3.Cap2228
open Collatz.RiseCaps Collatz.RiseCapsStaticR3Kernel Collatz.RiseCapsStaticR3

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

private theorem sub_1_1_s1_g1 : ValidSubRect3 2228 2246 1 7 false 1 23 false 0 0 1 1112 1 1 14 2246 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T001.rSeg1 Collatz.RiseCapsR3.Cap2228.T001.lPart1

private theorem sub_1_1_s1_g2 : ValidSubRect3 2228 2246 1 7 false 1 23 false 0 0 1112 2225 1 1 14 2246 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T002.rSeg1 Collatz.RiseCapsR3.Cap2228.T002.lPart1

private theorem sub_1_1_s1_g3 : ValidSubRect3 2228 2246 1 7 false 1 23 false 0 0 2225 2228 1 1 14 2246 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T003.rSeg1 Collatz.RiseCapsR3.Cap2228.T003.lPart1

private theorem ssl_1_1_s1 : ValidSubRect3 2228 2246 1 7 false 1 23 false 0 0 1 2228 1 1 14 2246 1 :=
  ValidSubRect3.widenS (by decide) (by decide) (ValidSubRect3.joinA (by decide) (ValidSubRect3.joinA (by decide) sub_1_1_s1_g1 sub_1_1_s1_g2) sub_1_1_s1_g3)

private theorem rect_1_1 : ValidRect3 2228 2246 1 7 false 1 23 false :=
  validRect3_of_T0 (s_min := 14) (s_hi := 2246) (by decide) (by decide) ssl_1_1_s1

private theorem ssl_1_2_s1 : ValidSubRect3 2228 2246 8 23 false 1 23 false 3 2 1 2228 4 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_2_s2_g1 : ValidSubRect3 2228 2246 8 23 false 1 23 false 3 2 1 2228 4 1 15 2239 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T004.rSeg1 Collatz.RiseCapsR3.Cap2228.T004.lPart1

private theorem ssl_1_2_s2 : ValidSubRect3 2228 2246 8 23 false 1 23 false 3 2 1 2228 4 1 15 2239 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_2_s2_g1

private theorem sub_1_2_clamp : ValidSubRect3 2228 2246 8 23 false 1 23 false 3 2 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_2 : ValidRect3 2228 2246 8 23 false 1 23 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 2239) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_2_s1 ssl_1_2_s2) sub_1_2_clamp

private theorem ssl_1_3_s1 : ValidSubRect3 2228 2246 24 63 false 1 23 false 11 7 1 2228 12 1 14 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_3_s2_g1 : ValidSubRect3 2228 2246 24 63 false 1 23 false 11 7 1 2223 12 1 17 2223 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T005.rSeg1 Collatz.RiseCapsR3.Cap2228.T005.lPart1

private theorem ssl_1_3_s2 : ValidSubRect3 2228 2246 24 63 false 1 23 false 11 7 1 2228 12 1 17 2223 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_3_s2_g1

private theorem sub_1_3_clamp : ValidSubRect3 2228 2246 24 63 false 1 23 false 11 7 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_3 : ValidRect3 2228 2246 24 63 false 1 23 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 2223) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_3_s1 ssl_1_3_s2) sub_1_3_clamp

private theorem ssl_1_4_s1 : ValidSubRect3 2228 2246 64 383 false 1 23 false 36 22 1 2228 37 1 14 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_4_s2_g1 : ValidSubRect3 2228 2246 64 383 false 1 23 false 36 22 1 2183 37 1 17 2183 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T006.rSeg1 Collatz.RiseCapsR3.Cap2228.T006.lPart1

private theorem ssl_1_4_s2 : ValidSubRect3 2228 2246 64 383 false 1 23 false 36 22 1 2228 37 1 17 2183 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_4_s2_g1

private theorem sub_1_4_clamp : ValidSubRect3 2228 2246 64 383 false 1 23 false 36 22 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_4 : ValidRect3 2228 2246 64 383 false 1 23 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 2183) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_4_s1 ssl_1_4_s2) sub_1_4_clamp

private theorem ssl_1_5_s1 : ValidSubRect3 2228 2246 384 1791 false 1 23 false 236 139 1 2228 237 1 14 18 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_5_s2_g1 : ValidSubRect3 2228 2246 384 1791 false 1 23 false 236 139 1 1863 237 1 19 1863 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T007.rSeg1 Collatz.RiseCapsR3.Cap2228.T007.lPart1

private theorem ssl_1_5_s2 : ValidSubRect3 2228 2246 384 1791 false 1 23 false 236 139 1 2228 237 1 19 1863 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_5_s2_g1

private theorem sub_1_5_clamp : ValidSubRect3 2228 2246 384 1791 false 1 23 false 236 139 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_5 : ValidRect3 2228 2246 384 1791 false 1 23 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 1863) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_5_s1 ssl_1_5_s2) sub_1_5_clamp

private theorem rect_1_6 : ValidRect3 2228 2246 1792 1792 true 1 23 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid1 : ValidRect3 2228 2246 1 1 true 1 23 false := (ValidRect3.joinL (L_mid := 8) (by decide) rect_1_1 (ValidRect3.joinL (L_mid := 24) (by decide) rect_1_2 (ValidRect3.joinL (L_mid := 64) (by decide) rect_1_3 (ValidRect3.joinL (L_mid := 384) (by decide) rect_1_4 (ValidRect3.joinL (L_mid := 1792) (by decide) rect_1_5 rect_1_6)))))

private theorem ssl_2_1_s1 : ValidSubRect3 2228 2246 1 63 false 24 159 false 11 7 1 2228 12 1 14 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_1_s2_g1 : ValidSubRect3 2228 2246 1 63 false 24 159 false 11 7 1 2228 12 1 17 2246 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T008.rSeg1 Collatz.RiseCapsR3.Cap2228.T008.lPart1

private theorem ssl_2_1_s2 : ValidSubRect3 2228 2246 1 63 false 24 159 false 11 7 1 2228 12 1 17 2246 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_1_s2_g1

private theorem sub_2_1_clamp : ValidSubRect3 2228 2246 1 63 false 24 159 false 11 7 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_1 : ValidRect3 2228 2246 1 63 false 24 159 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 2246) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_2_1_s1 ssl_2_1_s2) sub_2_1_clamp

private theorem ssl_2_2_s1 : ValidSubRect3 2228 2246 64 383 false 24 159 false 49 29 1 2228 50 1 14 17 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_2_s2_g1 : ValidSubRect3 2228 2246 64 383 false 24 159 false 49 29 1 2183 50 1 18 2183 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T009.rSeg1 Collatz.RiseCapsR3.Cap2228.T009.lPart1

private theorem ssl_2_2_s2 : ValidSubRect3 2228 2246 64 383 false 24 159 false 49 29 1 2228 50 1 18 2183 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_2_s2_g1

private theorem sub_2_2_clamp : ValidSubRect3 2228 2246 64 383 false 24 159 false 49 29 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_2 : ValidRect3 2228 2246 64 383 false 24 159 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 2183) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_2_2_s1 ssl_2_2_s2) sub_2_2_clamp

private theorem ssl_2_3_s1 : ValidSubRect3 2228 2246 384 1791 false 24 159 false 249 146 1 2228 250 1 14 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_3_s2_g1 : ValidSubRect3 2228 2246 384 1791 false 24 159 false 249 146 1 1863 250 1 20 1863 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap2228.T010.rSeg1 Collatz.RiseCapsR3.Cap2228.T010.lPart1

private theorem ssl_2_3_s2 : ValidSubRect3 2228 2246 384 1791 false 24 159 false 249 146 1 2228 250 1 20 1863 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_3_s2_g1

private theorem sub_2_3_clamp : ValidSubRect3 2228 2246 384 1791 false 24 159 false 249 146 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_3 : ValidRect3 2228 2246 384 1791 false 24 159 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 1863) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_2_3_s1 ssl_2_3_s2) sub_2_3_clamp

private theorem rect_2_4 : ValidRect3 2228 2246 1792 1792 true 24 159 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid2 : ValidRect3 2228 2246 1 1 true 24 159 false := (ValidRect3.joinL (L_mid := 64) (by decide) rect_2_1 (ValidRect3.joinL (L_mid := 384) (by decide) rect_2_2 (ValidRect3.joinL (L_mid := 1792) (by decide) rect_2_3 rect_2_4)))

private theorem ssl_3_1_s1 : ValidSubRect3 2228 2246 1 1791 false 160 160 true 92 54 1 2228 93 1 14 20 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_1_s2_g1 : ValidSubRect3 2228 2246 1 1791 false 160 160 true 92 54 1 2228 93 1 21 2246 1 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap2228.T011.rPart1 Collatz.RiseCapsR3.Cap2228.T011.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap2228.T011.rPart3 Collatz.RiseCapsR3.Cap2228.T011.rPart4)) Collatz.RiseCapsR3.Cap2228.T011.lPart1

private theorem ssl_3_1_s2 : ValidSubRect3 2228 2246 1 1791 false 160 160 true 92 54 1 2228 93 1 21 2246 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_1_s2_g1

private theorem sub_3_1_clamp : ValidSubRect3 2228 2246 1 1791 false 160 160 true 92 54 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_1 : ValidRect3 2228 2246 1 1791 false 160 160 true :=
  validRect3_of_shifted (s_min := 14) (s_hi := 2246) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_3_1_s1 ssl_3_1_s2) sub_3_1_clamp

private theorem rect_3_2 : ValidRect3 2228 2246 1792 1792 true 160 160 true :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid3 : ValidRect3 2228 2246 1 1 true 160 160 true := (ValidRect3.joinL (L_mid := 1792) (by decide) rect_3_1 rect_3_2)

private theorem allCutoffs : CertCutoffRange3 2228 2246 0 2228 := (CertCutoffRange3.join (CertCutoffRange3.join Collatz.RiseCapsR3.Cap2228.cutPart1 Collatz.RiseCapsR3.Cap2228.cutPart2) Collatz.RiseCapsR3.Cap2228.cutPart3)

private theorem allRects : ValidRect3 2228 2246 1 1 true 1 1 true := (ValidRect3.joinD (D_mid := 24) (by decide) dBandValid1 (ValidRect3.joinD (D_mid := 160) (by decide) dBandValid2 dBandValid3))

theorem valid : RiseCap.Valid 3 2228 2246 :=
  validR3_of_cutoffs_and_rect allCutoffs allRects

end Collatz.RiseCapsR3.Cap2228
