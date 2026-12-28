import Collatz.RiseCapsStaticR3
import Collatz.RiseCapsR3.Cap1371.Batch002
import Collatz.RiseCapsR3.Cap1371.T005R01
import Collatz.RiseCapsR3.Cap1371.Batch001
import Collatz.RiseCapsR3.Cap1371.T005R02
import Collatz.RiseCapsR3.Cap1371.Cutoffs01
import Collatz.RiseCapsR3.Cap1371.Cutoffs02
import Collatz.RiseCapsR3.Cap1371.T005Tab
import Collatz.RiseCapsR3.Cap1371.T005R03

namespace Collatz.RiseCapsR3.Cap1371
open Collatz.RiseCaps Collatz.RiseCapsStaticR3Kernel Collatz.RiseCapsStaticR3

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

private theorem sub_1_1_s1_g1 : ValidSubRect3 1371 1390 1 7 false 1 63 false 0 0 1 1371 1 1 14 1389 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap1371.T001.rSeg1 Collatz.RiseCapsR3.Cap1371.T001.lPart1

private theorem ssl_1_1_s1 : ValidSubRect3 1371 1390 1 7 false 1 63 false 0 0 1 1371 1 1 14 1389 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_1_s1_g1

private theorem rect_1_1 : ValidRect3 1371 1390 1 7 false 1 63 false :=
  validRect3_of_T0 (s_min := 14) (s_hi := 1389) (by decide) (by decide) ssl_1_1_s1

private theorem ssl_1_2_s1 : ValidSubRect3 1371 1390 8 23 false 1 63 false 3 2 1 1371 4 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_2_s2_g1 : ValidSubRect3 1371 1390 8 23 false 1 63 false 3 2 1 1371 4 1 15 1382 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap1371.T002.rSeg1 Collatz.RiseCapsR3.Cap1371.T002.lPart1

private theorem ssl_1_2_s2 : ValidSubRect3 1371 1390 8 23 false 1 63 false 3 2 1 1371 4 1 15 1382 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_2_s2_g1

private theorem sub_1_2_clamp : ValidSubRect3 1371 1390 8 23 false 1 63 false 3 2 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_2 : ValidRect3 1371 1390 8 23 false 1 63 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 1382) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_2_s1 ssl_1_2_s2) sub_1_2_clamp

private theorem ssl_1_3_s1 : ValidSubRect3 1371 1390 24 159 false 1 63 false 11 7 1 1371 12 1 14 16 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_3_s2_g1 : ValidSubRect3 1371 1390 24 159 false 1 63 false 11 7 1 1366 12 1 17 1366 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap1371.T003.rSeg1 Collatz.RiseCapsR3.Cap1371.T003.lPart1

private theorem ssl_1_3_s2 : ValidSubRect3 1371 1390 24 159 false 1 63 false 11 7 1 1371 12 1 17 1366 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_3_s2_g1

private theorem sub_1_3_clamp : ValidSubRect3 1371 1390 24 159 false 1 63 false 11 7 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_3 : ValidRect3 1371 1390 24 159 false 1 63 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 1366) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_3_s1 ssl_1_3_s2) sub_1_3_clamp

private theorem ssl_1_4_s1 : ValidSubRect3 1371 1390 160 895 false 1 63 false 95 56 1 1371 96 1 14 18 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_4_s2_g1 : ValidSubRect3 1371 1390 160 895 false 1 63 false 95 56 1 1230 96 1 19 1230 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap1371.T004.rSeg1 Collatz.RiseCapsR3.Cap1371.T004.lPart1

private theorem ssl_1_4_s2 : ValidSubRect3 1371 1390 160 895 false 1 63 false 95 56 1 1371 96 1 19 1230 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_4_s2_g1

private theorem sub_1_4_clamp : ValidSubRect3 1371 1390 160 895 false 1 63 false 95 56 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_4 : ValidRect3 1371 1390 160 895 false 1 63 false :=
  validRect3_of_shifted (s_min := 14) (s_hi := 1230) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_4_s1 ssl_1_4_s2) sub_1_4_clamp

private theorem rect_1_5 : ValidRect3 1371 1390 896 896 true 1 63 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid1 : ValidRect3 1371 1390 1 1 true 1 63 false := (ValidRect3.joinL (L_mid := 8) (by decide) rect_1_1 (ValidRect3.joinL (L_mid := 24) (by decide) rect_1_2 (ValidRect3.joinL (L_mid := 160) (by decide) rect_1_3 (ValidRect3.joinL (L_mid := 896) (by decide) rect_1_4 rect_1_5))))

private theorem ssl_2_1_s1 : ValidSubRect3 1371 1390 1 895 false 64 64 true 35 21 1 1371 36 1 14 17 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_1_s2_g1 : ValidSubRect3 1371 1390 1 895 false 64 64 true 35 21 1 1371 36 1 18 1389 1 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap1371.T005.rPart1 Collatz.RiseCapsR3.Cap1371.T005.rPart2) Collatz.RiseCapsR3.Cap1371.T005.rPart3) Collatz.RiseCapsR3.Cap1371.T005.lPart1

private theorem ssl_2_1_s2 : ValidSubRect3 1371 1390 1 895 false 64 64 true 35 21 1 1371 36 1 18 1389 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_1_s2_g1

private theorem sub_2_1_clamp : ValidSubRect3 1371 1390 1 895 false 64 64 true 35 21 2 14 1 1 14 14 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_1 : ValidRect3 1371 1390 1 895 false 64 64 true :=
  validRect3_of_shifted (s_min := 14) (s_hi := 1389) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_2_1_s1 ssl_2_1_s2) sub_2_1_clamp

private theorem rect_2_2 : ValidRect3 1371 1390 896 896 true 64 64 true :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid2 : ValidRect3 1371 1390 1 1 true 64 64 true := (ValidRect3.joinL (L_mid := 896) (by decide) rect_2_1 rect_2_2)

private theorem allCutoffs : CertCutoffRange3 1371 1390 0 1371 := (CertCutoffRange3.join Collatz.RiseCapsR3.Cap1371.cutPart1 Collatz.RiseCapsR3.Cap1371.cutPart2)

private theorem allRects : ValidRect3 1371 1390 1 1 true 1 1 true := (ValidRect3.joinD (D_mid := 64) (by decide) dBandValid1 dBandValid2)

theorem valid : RiseCap.Valid 3 1371 1390 :=
  validR3_of_cutoffs_and_rect allCutoffs allRects

end Collatz.RiseCapsR3.Cap1371
