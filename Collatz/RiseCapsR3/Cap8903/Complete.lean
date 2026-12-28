import Collatz.RiseCapsStaticR3
import Collatz.RiseCapsStaticR3Split
import Collatz.RiseCapsR3.Cap8903.HeavyL01
import Collatz.RiseCapsR3.Cap8903.AuxR2
import Collatz.RiseCapsR3.Cap8903.T027R06
import Collatz.RiseCapsR3.Cap8903.Batch010
import Collatz.RiseCapsR3.Cap8903.T027R05
import Collatz.RiseCapsR3.Cap8903.T028R03
import Collatz.RiseCapsR3.Cap8903.Cutoffs01
import Collatz.RiseCapsR3.Cap8903.Cutoffs02
import Collatz.RiseCapsR3.Cap8903.Cutoffs03
import Collatz.RiseCapsR3.Cap8903.Cutoffs04
import Collatz.RiseCapsR3.Cap8903.Batch001
import Collatz.RiseCapsR3.Cap8903.Batch002
import Collatz.RiseCapsR3.Cap8903.Batch003
import Collatz.RiseCapsR3.Cap8903.Batch004
import Collatz.RiseCapsR3.Cap8903.T012Tab
import Collatz.RiseCapsR3.Cap8903.T012R01
import Collatz.RiseCapsR3.Cap8903.T012R02
import Collatz.RiseCapsR3.Cap8903.T012R03
import Collatz.RiseCapsR3.Cap8903.Batch005
import Collatz.RiseCapsR3.Cap8903.Batch006
import Collatz.RiseCapsR3.Cap8903.Batch007
import Collatz.RiseCapsR3.Cap8903.Batch008
import Collatz.RiseCapsR3.Cap8903.T017Tab
import Collatz.RiseCapsR3.Cap8903.T017R01
import Collatz.RiseCapsR3.Cap8903.T017R02
import Collatz.RiseCapsR3.Cap8903.T017R03
import Collatz.RiseCapsR3.Cap8903.Batch009
import Collatz.RiseCapsR3.Cap8903.T019Tab
import Collatz.RiseCapsR3.Cap8903.T019R01
import Collatz.RiseCapsR3.Cap8903.T019R02
import Collatz.RiseCapsR3.Cap8903.T019R03
import Collatz.RiseCapsR3.Cap8903.T019R04
import Collatz.RiseCapsR3.Cap8903.T020Tab
import Collatz.RiseCapsR3.Cap8903.T020R01
import Collatz.RiseCapsR3.Cap8903.T020R02
import Collatz.RiseCapsR3.Cap8903.T020R03
import Collatz.RiseCapsR3.Cap8903.T020R04
import Collatz.RiseCapsR3.Cap8903.T021Tab
import Collatz.RiseCapsR3.Cap8903.T021R01
import Collatz.RiseCapsR3.Cap8903.T021R02
import Collatz.RiseCapsR3.Cap8903.T021R03
import Collatz.RiseCapsR3.Cap8903.T021R04
import Collatz.RiseCapsR3.Cap8903.T022Tab
import Collatz.RiseCapsR3.Cap8903.T022R01
import Collatz.RiseCapsR3.Cap8903.T022R02
import Collatz.RiseCapsR3.Cap8903.T022R03
import Collatz.RiseCapsR3.Cap8903.T022R04
import Collatz.RiseCapsR3.Cap8903.T023Tab
import Collatz.RiseCapsR3.Cap8903.T023R01
import Collatz.RiseCapsR3.Cap8903.T023R02
import Collatz.RiseCapsR3.Cap8903.T023R03
import Collatz.RiseCapsR3.Cap8903.T025Tab
import Collatz.RiseCapsR3.Cap8903.T025R01
import Collatz.RiseCapsR3.Cap8903.T025R02
import Collatz.RiseCapsR3.Cap8903.T025R03
import Collatz.RiseCapsR3.Cap8903.T025R04
import Collatz.RiseCapsR3.Cap8903.T026Tab
import Collatz.RiseCapsR3.Cap8903.T026R01
import Collatz.RiseCapsR3.Cap8903.T026R02
import Collatz.RiseCapsR3.Cap8903.T026R03
import Collatz.RiseCapsR3.Cap8903.T026R04
import Collatz.RiseCapsR3.Cap8903.T027Tab
import Collatz.RiseCapsR3.Cap8903.T027R01
import Collatz.RiseCapsR3.Cap8903.T027R02
import Collatz.RiseCapsR3.Cap8903.T027R03
import Collatz.RiseCapsR3.Cap8903.T027R04
import Collatz.RiseCapsR3.Cap8903.T028Tab
import Collatz.RiseCapsR3.Cap8903.T028R01
import Collatz.RiseCapsR3.Cap8903.T028R02

namespace Collatz.RiseCapsR3.Cap8903
open Collatz.RiseCaps Collatz.RiseCapsStaticR3Kernel Collatz.RiseCapsStaticR3

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 65536
set_option Elab.async false

private theorem sub_1_1_s1_g1 : ValidSubRect3 8903 8929 1 7 false 1 23 false 3 2 1 4482 4 1 19 4482 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T001.rSeg1 Collatz.RiseCapsR3.Cap8903.T001.lPart1

private theorem ssl_1_1_s1 : ValidSubRect3 8903 8929 1 7 false 1 23 false 3 2 1 8903 4 1 19 4482 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_1_s1_g1

private theorem sub_1_1_s2_g1 : ValidSubRect3 8903 8929 1 7 false 1 23 false 3 2 1 8903 4 1 4483 8921 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T002.rSeg1 Collatz.RiseCapsR3.Cap8903.T002.lPart1

private theorem ssl_1_1_s2 : ValidSubRect3 8903 8929 1 7 false 1 23 false 3 2 1 8903 4 1 4483 8921 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_1_s2_g1

private theorem sub_1_1_clamp : ValidSubRect3 8903 8929 1 7 false 1 23 false 3 2 2 19 1 1 19 19 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T003.rSeg1 Collatz.RiseCapsR3.Cap8903.T003.lPart1

private theorem rect_1_1 : ValidRect3 8903 8929 1 7 false 1 23 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 8921) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_1_s1 ssl_1_1_s2) sub_1_1_clamp

private theorem sub_1_2_s1_g1 : ValidSubRect3 8903 8929 8 23 false 1 23 false 6 4 1 8903 7 1 19 8914 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T004.rSeg1 Collatz.RiseCapsR3.Cap8903.T004.lPart1

private theorem ssl_1_2_s1 : ValidSubRect3 8903 8929 8 23 false 1 23 false 6 4 1 8903 7 1 19 8914 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_2_s1_g1

private theorem sub_1_2_clamp : ValidSubRect3 8903 8929 8 23 false 1 23 false 6 4 2 19 1 1 19 19 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T005.rSeg1 Collatz.RiseCapsR3.Cap8903.T005.lPart1

private theorem rect_1_2 : ValidRect3 8903 8929 8 23 false 1 23 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 8914) (by decide) (by decide) ssl_1_2_s1 sub_1_2_clamp

private theorem ssl_1_3_s1 : ValidSubRect3 8903 8929 24 63 false 1 23 false 12 8 1 8903 13 1 19 20 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_3_s2_g1 : ValidSubRect3 8903 8929 24 63 false 1 23 false 12 8 1 8898 13 1 21 8898 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T006.rSeg1 Collatz.RiseCapsR3.Cap8903.T006.lPart1

private theorem ssl_1_3_s2 : ValidSubRect3 8903 8929 24 63 false 1 23 false 12 8 1 8903 13 1 21 8898 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_3_s2_g1

private theorem sub_1_3_clamp : ValidSubRect3 8903 8929 24 63 false 1 23 false 12 8 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_3 : ValidRect3 8903 8929 24 63 false 1 23 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 8898) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_3_s1 ssl_1_3_s2) sub_1_3_clamp

private theorem ssl_1_4_s1 : ValidSubRect3 8903 8929 64 159 false 1 23 false 37 22 1 8903 38 1 19 20 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_4_s2_g1 : ValidSubRect3 8903 8929 64 159 false 1 23 false 37 22 1 8858 38 1 21 8858 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T007.rSeg1 Collatz.RiseCapsR3.Cap8903.T007.lPart1

private theorem ssl_1_4_s2 : ValidSubRect3 8903 8929 64 159 false 1 23 false 37 22 1 8903 38 1 21 8858 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_4_s2_g1

private theorem sub_1_4_clamp : ValidSubRect3 8903 8929 64 159 false 1 23 false 37 22 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_4 : ValidRect3 8903 8929 64 159 false 1 23 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 8858) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_4_s1 ssl_1_4_s2) sub_1_4_clamp

private theorem ssl_1_5_s1 : ValidSubRect3 8903 8929 160 383 false 1 23 false 98 58 1 8903 99 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_5_s2_g1 : ValidSubRect3 8903 8929 160 383 false 1 23 false 98 58 1 8762 99 1 20 8762 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T008.rSeg1 Collatz.RiseCapsR3.Cap8903.T008.lPart1

private theorem ssl_1_5_s2 : ValidSubRect3 8903 8929 160 383 false 1 23 false 98 58 1 8903 99 1 20 8762 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_5_s2_g1

private theorem sub_1_5_clamp : ValidSubRect3 8903 8929 160 383 false 1 23 false 98 58 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_5 : ValidRect3 8903 8929 160 383 false 1 23 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 8762) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_5_s1 ssl_1_5_s2) sub_1_5_clamp

private theorem ssl_1_6_s1 : ValidSubRect3 8903 8929 384 895 false 1 23 false 238 140 1 8903 239 1 19 21 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_6_s2_g1 : ValidSubRect3 8903 8929 384 895 false 1 23 false 238 140 1 8538 239 1 22 8538 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T009.rSeg1 Collatz.RiseCapsR3.Cap8903.T009.lPart1

private theorem ssl_1_6_s2 : ValidSubRect3 8903 8929 384 895 false 1 23 false 238 140 1 8903 239 1 22 8538 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_6_s2_g1

private theorem sub_1_6_clamp : ValidSubRect3 8903 8929 384 895 false 1 23 false 238 140 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_6 : ValidRect3 8903 8929 384 895 false 1 23 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 8538) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_6_s1 ssl_1_6_s2) sub_1_6_clamp

private theorem ssl_1_7_s1 : ValidSubRect3 8903 8929 896 2687 false 1 23 false 561 329 1 8903 562 1 19 21 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_7_s2_g1 : ValidSubRect3 8903 8929 896 2687 false 1 23 false 561 329 1 8026 562 1 22 8026 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T010.rSeg1 Collatz.RiseCapsR3.Cap8903.T010.lPart1

private theorem ssl_1_7_s2 : ValidSubRect3 8903 8929 896 2687 false 1 23 false 561 329 1 8903 562 1 22 8026 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_7_s2_g1

private theorem sub_1_7_clamp : ValidSubRect3 8903 8929 896 2687 false 1 23 false 561 329 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_7 : ValidRect3 8903 8929 896 2687 false 1 23 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 8026) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_7_s1 ssl_1_7_s2) sub_1_7_clamp

private theorem ssl_1_8_s1 : ValidSubRect3 8903 8929 2688 6911 false 1 23 false 1692 990 1 8903 1693 1 19 20 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_1_8_s2_g1 : ValidSubRect3 8903 8929 2688 6911 false 1 23 false 1692 990 1 6234 1693 1 21 6234 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T011.rSeg1 Collatz.RiseCapsR3.Cap8903.T011.lPart1

private theorem ssl_1_8_s2 : ValidSubRect3 8903 8929 2688 6911 false 1 23 false 1692 990 1 8903 1693 1 21 6234 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_1_8_s2_g1

private theorem sub_1_8_clamp : ValidSubRect3 8903 8929 2688 6911 false 1 23 false 1692 990 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_1_8 : ValidRect3 8903 8929 2688 6911 false 1 23 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 6234) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_1_8_s1 ssl_1_8_s2) sub_1_8_clamp

private theorem rect_1_9 : ValidRect3 8903 8929 6912 6912 true 1 23 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid1 : ValidRect3 8903 8929 1 1 true 1 23 false := (ValidRect3.joinL (L_mid := 8) (by decide) rect_1_1 (ValidRect3.joinL (L_mid := 24) (by decide) rect_1_2 (ValidRect3.joinL (L_mid := 64) (by decide) rect_1_3 (ValidRect3.joinL (L_mid := 160) (by decide) rect_1_4 (ValidRect3.joinL (L_mid := 384) (by decide) rect_1_5 (ValidRect3.joinL (L_mid := 896) (by decide) rect_1_6 (ValidRect3.joinL (L_mid := 2688) (by decide) rect_1_7 (ValidRect3.joinL (L_mid := 6912) (by decide) rect_1_8 rect_1_9))))))))

private theorem ssl_2_1_s1 : ValidSubRect3 8903 8929 1 23 false 24 159 false 12 8 1 8903 12 2 19 20 2 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_1_s2_g1 : ValidSubRect3 8903 8929 1 23 false 24 159 false 12 8 1 8903 12 2 21 8921 2 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T012.rPart1 Collatz.RiseCapsR3.Cap8903.T012.rPart2) Collatz.RiseCapsR3.Cap8903.T012.rPart3) Collatz.RiseCapsR3.Cap8903.T012.lPart1

private theorem ssl_2_1_s2 : ValidSubRect3 8903 8929 1 23 false 24 159 false 12 8 1 8903 12 2 21 8921 2 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_1_s2_g1

private theorem sub_2_1_clamp : ValidSubRect3 8903 8929 1 23 false 24 159 false 12 8 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_1 : ValidRect3 8903 8929 1 23 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8921) (M := 6) (K := 2) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) (ValidSubRect3.joinS (by decide) ssl_2_1_s1 ssl_2_1_s2) sub_2_1_clamp

private theorem ssl_2_2_s1 : ValidSubRect3 8903 8929 24 63 false 24 159 false 25 15 1 8903 24 3 19 21 3 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_2_s2_g1 : ValidSubRect3 8903 8929 24 63 false 24 159 false 25 15 1 8898 24 3 22 8898 3 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T013.rSeg1 Collatz.RiseCapsR3.Cap8903.T013.lPart1

private theorem ssl_2_2_s2 : ValidSubRect3 8903 8929 24 63 false 24 159 false 25 15 1 8903 24 3 22 8898 3 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_2_s2_g1

private theorem sub_2_2_clamp : ValidSubRect3 8903 8929 24 63 false 24 159 false 25 15 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_2 : ValidRect3 8903 8929 24 63 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8898) (M := 8) (K := 3) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) (ValidSubRect3.joinS (by decide) ssl_2_2_s1 ssl_2_2_s2) sub_2_2_clamp

private theorem sub_2_3_s1_g1 : ValidSubRect3 8903 8929 64 159 false 24 159 false 52 31 1 8858 51 3 19 8858 3 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T014.rSeg1 Collatz.RiseCapsR3.Cap8903.T014.lPart1

private theorem ssl_2_3_s1 : ValidSubRect3 8903 8929 64 159 false 24 159 false 52 31 1 8903 51 3 19 8858 3 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_3_s1_g1

private theorem sub_2_3_clamp : ValidSubRect3 8903 8929 64 159 false 24 159 false 52 31 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_3 : ValidRect3 8903 8929 64 159 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8858) (M := 17) (K := 3) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) ssl_2_3_s1 sub_2_3_clamp

private theorem sub_2_4_s1_g1 : ValidSubRect3 8903 8929 160 383 false 24 159 false 112 66 1 8762 111 3 19 8762 3 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T015.rSeg1 Collatz.RiseCapsR3.Cap8903.T015.lPart1

private theorem ssl_2_4_s1 : ValidSubRect3 8903 8929 160 383 false 24 159 false 112 66 1 8903 111 3 19 8762 3 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_4_s1_g1

private theorem sub_2_4_clamp : ValidSubRect3 8903 8929 160 383 false 24 159 false 112 66 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_4 : ValidRect3 8903 8929 160 383 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8762) (M := 37) (K := 3) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) ssl_2_4_s1 sub_2_4_clamp

private theorem sub_2_5_s1_g1 : ValidSubRect3 8903 8929 384 895 false 24 159 false 253 148 1 8538 252 3 19 8538 3 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T016.rSeg1 Collatz.RiseCapsR3.Cap8903.T016.lPart1

private theorem ssl_2_5_s1 : ValidSubRect3 8903 8929 384 895 false 24 159 false 253 148 1 8903 252 3 19 8538 3 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_5_s1_g1

private theorem sub_2_5_clamp : ValidSubRect3 8903 8929 384 895 false 24 159 false 253 148 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_5 : ValidRect3 8903 8929 384 895 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8538) (M := 84) (K := 3) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) ssl_2_5_s1 sub_2_5_clamp

private theorem ssl_2_6_s1 : ValidSubRect3 8903 8929 896 2687 false 24 159 false 576 337 1 8903 576 2 19 20 2 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_6_s2_g1 : ValidSubRect3 8903 8929 896 2687 false 24 159 false 576 337 1 8026 576 2 21 8026 2 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T017.rPart1 Collatz.RiseCapsR3.Cap8903.T017.rPart2) Collatz.RiseCapsR3.Cap8903.T017.rPart3) Collatz.RiseCapsR3.Cap8903.T017.lPart1

private theorem ssl_2_6_s2 : ValidSubRect3 8903 8929 896 2687 false 24 159 false 576 337 1 8903 576 2 21 8026 2 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_6_s2_g1

private theorem sub_2_6_clamp : ValidSubRect3 8903 8929 896 2687 false 24 159 false 576 337 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_6 : ValidRect3 8903 8929 896 2687 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8026) (M := 288) (K := 2) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) (ValidSubRect3.joinS (by decide) ssl_2_6_s1 ssl_2_6_s2) sub_2_6_clamp

private theorem ssl_2_7_s1 : ValidSubRect3 8903 8929 2688 6911 false 24 159 false 1705 998 1 8903 1704 3 19 21 3 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_2_7_s2_g1 : ValidSubRect3 8903 8929 2688 6911 false 24 159 false 1705 998 1 6234 1704 3 22 6234 3 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T018.rSeg1 Collatz.RiseCapsR3.Cap8903.T018.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T018.rSeg1 Collatz.RiseCapsR3.Cap8903.T018.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T018.rSeg1 Collatz.RiseCapsR3.Cap8903.T018.lPart1_r2
    | r + 3, h => absurd h (by omega))

private theorem ssl_2_7_s2 : ValidSubRect3 8903 8929 2688 6911 false 24 159 false 1705 998 1 8903 1704 3 22 6234 3 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_2_7_s2_g1

private theorem sub_2_7_clamp : ValidSubRect3 8903 8929 2688 6911 false 24 159 false 1705 998 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_2_7 : ValidRect3 8903 8929 2688 6911 false 24 159 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 6234) (M := 568) (K := 3) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) (ValidSubRect3.joinS (by decide) ssl_2_7_s1 ssl_2_7_s2) sub_2_7_clamp

private theorem rect_2_8 : ValidRect3 8903 8929 6912 6912 true 24 159 false :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid2 : ValidRect3 8903 8929 1 1 true 24 159 false := (ValidRect3.joinL (L_mid := 24) (by decide) rect_2_1 (ValidRect3.joinL (L_mid := 64) (by decide) rect_2_2 (ValidRect3.joinL (L_mid := 160) (by decide) rect_2_3 (ValidRect3.joinL (L_mid := 384) (by decide) rect_2_4 (ValidRect3.joinL (L_mid := 896) (by decide) rect_2_5 (ValidRect3.joinL (L_mid := 2688) (by decide) rect_2_6 (ValidRect3.joinL (L_mid := 6912) (by decide) rect_2_7 rect_2_8)))))))

private theorem sub_3_1_s1_g1 : ValidSubRect3 8903 8929 1 159 false 160 895 false 94 55 1 8903 90 6 19 8921 6 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T019.rPart1 Collatz.RiseCapsR3.Cap8903.T019.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T019.rPart3 Collatz.RiseCapsR3.Cap8903.T019.rPart4)) Collatz.RiseCapsR3.Cap8903.T019.lPart1

private theorem ssl_3_1_s1 : ValidSubRect3 8903 8929 1 159 false 160 895 false 94 55 1 8903 90 6 19 8921 6 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_1_s1_g1

private theorem sub_3_1_clamp : ValidSubRect3 8903 8929 1 159 false 160 895 false 94 55 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_1 : ValidRect3 8903 8929 1 159 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8921) (M := 15) (K := 6) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) ssl_3_1_s1 sub_3_1_clamp

private theorem sub_3_2_s1_g1 : ValidSubRect3 8903 8929 160 383 false 160 895 false 196 115 1 8762 192 6 19 8762 6 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T020.rPart1 Collatz.RiseCapsR3.Cap8903.T020.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T020.rPart3 Collatz.RiseCapsR3.Cap8903.T020.rPart4)) Collatz.RiseCapsR3.Cap8903.T020.lPart1

private theorem ssl_3_2_s1 : ValidSubRect3 8903 8929 160 383 false 160 895 false 196 115 1 8903 192 6 19 8762 6 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_2_s1_g1

private theorem sub_3_2_clamp : ValidSubRect3 8903 8929 160 383 false 160 895 false 196 115 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_2 : ValidRect3 8903 8929 160 383 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8762) (M := 32) (K := 6) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) ssl_3_2_s1 sub_3_2_clamp

private theorem ssl_3_3_s1 : ValidSubRect3 8903 8929 384 895 false 160 895 false 334 196 1 8903 330 6 19 24 6 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_3_s2_g1 : ValidSubRect3 8903 8929 384 895 false 160 895 false 334 196 1 8538 330 6 25 8538 6 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T021.rPart1 Collatz.RiseCapsR3.Cap8903.T021.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T021.rPart3 Collatz.RiseCapsR3.Cap8903.T021.rPart4)) Collatz.RiseCapsR3.Cap8903.T021.lPart1

private theorem ssl_3_3_s2 : ValidSubRect3 8903 8929 384 895 false 160 895 false 334 196 1 8903 330 6 25 8538 6 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_3_s2_g1

private theorem sub_3_3_clamp : ValidSubRect3 8903 8929 384 895 false 160 895 false 334 196 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_3 : ValidRect3 8903 8929 384 895 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8538) (M := 55) (K := 6) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) (ValidSubRect3.joinS (by decide) ssl_3_3_s1 ssl_3_3_s2) sub_3_3_clamp

private theorem ssl_3_4_s1 : ValidSubRect3 8903 8929 896 2687 false 160 895 false 658 385 1 8903 656 4 19 22 4 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_4_s2_g1 : ValidSubRect3 8903 8929 896 2687 false 160 895 false 658 385 1 8026 656 4 23 8026 4 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T022.rPart1 Collatz.RiseCapsR3.Cap8903.T022.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T022.rPart3 Collatz.RiseCapsR3.Cap8903.T022.rPart4)) Collatz.RiseCapsR3.Cap8903.T022.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T022.rPart1 Collatz.RiseCapsR3.Cap8903.T022.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T022.rPart3 Collatz.RiseCapsR3.Cap8903.T022.rPart4)) Collatz.RiseCapsR3.Cap8903.T022.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T022.rPart1 Collatz.RiseCapsR3.Cap8903.T022.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T022.rPart3 Collatz.RiseCapsR3.Cap8903.T022.rPart4)) Collatz.RiseCapsR3.Cap8903.T022.lPart1_r2
    | 3, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T022.rPart1 Collatz.RiseCapsR3.Cap8903.T022.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T022.rPart3 Collatz.RiseCapsR3.Cap8903.T022.rPart4)) Collatz.RiseCapsR3.Cap8903.T022.lPart1_r3
    | r + 4, h => absurd h (by omega))

private theorem ssl_3_4_s2 : ValidSubRect3 8903 8929 896 2687 false 160 895 false 658 385 1 8903 656 4 23 8026 4 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_4_s2_g1

private theorem sub_3_4_clamp : ValidSubRect3 8903 8929 896 2687 false 160 895 false 658 385 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_4 : ValidRect3 8903 8929 896 2687 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8026) (M := 164) (K := 4) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) (ValidSubRect3.joinS (by decide) ssl_3_4_s1 ssl_3_4_s2) sub_3_4_clamp

private theorem sub_3_5_s1_g1 : ValidSubRect3 8903 8929 2688 5247 false 160 895 false 1790 1048 1 6234 1785 7 19 6234 7 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T023.rPart1 Collatz.RiseCapsR3.Cap8903.T023.rPart2) Collatz.RiseCapsR3.Cap8903.T023.rPart3) Collatz.RiseCapsR3.Cap8903.T023.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T023.rPart1 Collatz.RiseCapsR3.Cap8903.T023.rPart2) Collatz.RiseCapsR3.Cap8903.T023.rPart3) Collatz.RiseCapsR3.Cap8903.T023.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T023.rPart1 Collatz.RiseCapsR3.Cap8903.T023.rPart2) Collatz.RiseCapsR3.Cap8903.T023.rPart3) Collatz.RiseCapsR3.Cap8903.T023.lPart1_r2
    | 3, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T023.rPart1 Collatz.RiseCapsR3.Cap8903.T023.rPart2) Collatz.RiseCapsR3.Cap8903.T023.rPart3) Collatz.RiseCapsR3.Cap8903.T023.lPart1_r3
    | 4, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T023.rPart1 Collatz.RiseCapsR3.Cap8903.T023.rPart2) Collatz.RiseCapsR3.Cap8903.T023.rPart3) Collatz.RiseCapsR3.Cap8903.T023.lPart1_r4
    | 5, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T023.rPart1 Collatz.RiseCapsR3.Cap8903.T023.rPart2) Collatz.RiseCapsR3.Cap8903.T023.rPart3) Collatz.RiseCapsR3.Cap8903.T023.lPart1_r5
    | 6, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T023.rPart1 Collatz.RiseCapsR3.Cap8903.T023.rPart2) Collatz.RiseCapsR3.Cap8903.T023.rPart3) Collatz.RiseCapsR3.Cap8903.T023.lPart1_r6
    | r + 7, h => absurd h (by omega))

private theorem ssl_3_5_s1 : ValidSubRect3 8903 8929 2688 5247 false 160 895 false 1790 1048 1 8903 1785 7 19 6234 7 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_5_s1_g1

private theorem sub_3_5_clamp : ValidSubRect3 8903 8929 2688 5247 false 160 895 false 1790 1048 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_5 : ValidRect3 8903 8929 2688 5247 false 160 895 false :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 6234) (M := 255) (K := 7) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) ssl_3_5_s1 sub_3_5_clamp

private theorem ssl_3_6_s1 : ValidSubRect3 8903 8929 5248 5248 true 160 895 false 128 75 1 8903 129 1 19 3300 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_3_6_s2_g1 : ValidSubRect3 8903 8929 5248 5621 false 160 895 false 128 75 1 3674 129 1 3301 3674 1 :=
  subRect3_of_certs (by decide) (by decide) Collatz.RiseCapsR3.Cap8903.T024.rSeg1 Collatz.RiseCapsR3.Cap8903.T024.lPart1

private theorem ssl_3_6_s2 : ValidSubRect3 8903 8929 5248 5248 true 160 895 false 128 75 1 8903 129 1 3301 3674 1 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_3_6_s2_g1

private theorem sub_3_6_clamp : ValidSubRect3 8903 8929 5248 5248 true 160 895 false 128 75 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_3_6 : ValidRect3 8903 8929 5248 5248 true 160 895 false :=
  validRect3_of_shifted (s_min := 19) (s_hi := 3674) (by decide) (by decide) (ValidSubRect3.joinS (by decide) ssl_3_6_s1 ssl_3_6_s2) sub_3_6_clamp

private theorem dBandValid3 : ValidRect3 8903 8929 1 1 true 160 895 false := (ValidRect3.joinL (L_mid := 160) (by decide) rect_3_1 (ValidRect3.joinL (L_mid := 384) (by decide) rect_3_2 (ValidRect3.joinL (L_mid := 896) (by decide) rect_3_3 (ValidRect3.joinL (L_mid := 2688) (by decide) rect_3_4 (ValidRect3.joinL (L_mid := 5248) (by decide) rect_3_5 rect_3_6)))))

private theorem sub_4_1_s1_g1 : ValidSubRect3 8903 8929 1 895 false 896 896 true 558 327 1 3826 553 7 19 3826 7 :=
  subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T025.rPart1 Collatz.RiseCapsR3.Cap8903.T025.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T025.rPart3 Collatz.RiseCapsR3.Cap8903.T025.rPart4)) Collatz.RiseCapsR3.Cap8903.T025.lPart1

private theorem ssl_4_1_s1 : ValidSubRect3 8903 8929 1 895 false 896 896 true 558 327 1 8903 553 7 19 3826 7 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_4_1_s1_g1

private theorem sub_4_1_s2_g1 : ValidSubRect3 8903 8929 1 895 false 896 896 true 558 327 1 8903 553 7 3827 8921 7 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart1 Collatz.RiseCapsR3.Cap8903.T026.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart3 Collatz.RiseCapsR3.Cap8903.T026.rPart4)) Collatz.RiseCapsR3.Cap8903.T026.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart1 Collatz.RiseCapsR3.Cap8903.T026.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart3 Collatz.RiseCapsR3.Cap8903.T026.rPart4)) Collatz.RiseCapsR3.Cap8903.T026.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart1 Collatz.RiseCapsR3.Cap8903.T026.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart3 Collatz.RiseCapsR3.Cap8903.T026.rPart4)) Collatz.RiseCapsR3.Cap8903.T026.lPart1_r2
    | 3, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart1 Collatz.RiseCapsR3.Cap8903.T026.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart3 Collatz.RiseCapsR3.Cap8903.T026.rPart4)) Collatz.RiseCapsR3.Cap8903.T026.lPart1_r3
    | 4, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart1 Collatz.RiseCapsR3.Cap8903.T026.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart3 Collatz.RiseCapsR3.Cap8903.T026.rPart4)) Collatz.RiseCapsR3.Cap8903.T026.lPart1_r4
    | 5, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart1 Collatz.RiseCapsR3.Cap8903.T026.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart3 Collatz.RiseCapsR3.Cap8903.T026.rPart4)) Collatz.RiseCapsR3.Cap8903.T026.lPart1_r5
    | 6, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart1 Collatz.RiseCapsR3.Cap8903.T026.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T026.rPart3 Collatz.RiseCapsR3.Cap8903.T026.rPart4)) Collatz.RiseCapsR3.Cap8903.T026.lPart1_r6
    | r + 7, h => absurd h (by omega))

private theorem ssl_4_1_s2 : ValidSubRect3 8903 8929 1 895 false 896 896 true 558 327 1 8903 553 7 3827 8921 7 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_4_1_s2_g1

private theorem sub_4_1_clamp : ValidSubRect3 8903 8929 1 895 false 896 896 true 558 327 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_4_1 : ValidRect3 8903 8929 1 895 false 896 896 true :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8921) (M := 79) (K := 7) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8906_8923) (ValidSubRect3.joinS (by decide) ssl_4_1_s1 ssl_4_1_s2) sub_4_1_clamp

private theorem sub_4_2_s1_g1 : ValidSubRect3 8903 8929 896 3839 false 896 896 true 1123 657 1 8026 1116 9 19 8026 9 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r2
    | 3, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r3
    | 4, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r4
    | 5, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r5
    | 6, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r6
    | 7, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r7
    | 8, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart1 Collatz.RiseCapsR3.Cap8903.T027.rPart2) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart3 Collatz.RiseCapsR3.Cap8903.T027.rPart4)) (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T027.rPart5 Collatz.RiseCapsR3.Cap8903.T027.rPart6)) Collatz.RiseCapsR3.Cap8903.T027.lPart1_r8
    | r + 9, h => absurd h (by omega))

private theorem ssl_4_2_s1 : ValidSubRect3 8903 8929 896 3839 false 896 896 true 1123 657 1 8903 1116 9 19 8026 9 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_4_2_s1_g1

private theorem sub_4_2_clamp : ValidSubRect3 8903 8929 896 3839 false 896 896 true 1123 657 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_4_2 : ValidRect3 8903 8929 896 3839 false 896 896 true :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 8026) (M := 124) (K := 9) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8891_8909) ssl_4_2_s1 sub_4_2_clamp

private theorem ssl_4_3_s1 : ValidSubRect3 8903 8929 3840 5247 false 896 896 true 2338 1368 1 8903 2322 18 19 666 18 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem sub_4_3_s2_g1 : ValidSubRect3 8903 8929 3840 5247 false 896 896 true 2338 1368 1 5082 2322 18 667 5082 18 :=
  ValidSubRect3.of_residues (fun r hr =>
    match r, hr with
    | 0, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r0
    | 1, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r1
    | 2, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r2
    | 3, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r3
    | 4, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r4
    | 5, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r5
    | 6, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r6
    | 7, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r7
    | 8, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r8
    | 9, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r9
    | 10, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r10
    | 11, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r11
    | 12, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r12
    | 13, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r13
    | 14, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r14
    | 15, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r15
    | 16, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r16
    | 17, _ => subRect3_of_certs (by decide) (by decide) (CertSideR3.join (CertSideR3.join Collatz.RiseCapsR3.Cap8903.T028.rPart1 Collatz.RiseCapsR3.Cap8903.T028.rPart2) Collatz.RiseCapsR3.Cap8903.T028.rPart3) Collatz.RiseCapsR3.Cap8903.T028.lPart1_r17
    | r + 18, h => absurd h (by omega))

private theorem ssl_4_3_s2 : ValidSubRect3 8903 8929 3840 5247 false 896 896 true 2338 1368 1 8903 2322 18 667 5082 18 :=
  ValidSubRect3.widenS (by decide) (by decide) sub_4_3_s2_g1

private theorem sub_4_3_clamp : ValidSubRect3 8903 8929 3840 5247 false 896 896 true 2338 1368 2 19 1 1 19 19 1 :=
  subRect3_of_alg_empty (by decide) (by decide)

private theorem rect_4_3 : ValidRect3 8903 8929 3840 5247 false 896 896 true :=
  validRect3_of_dual_shifted (s_min := 19) (s_hi := 5082) (M := 129) (K := 18) (by decide) (by decide) (by decide) (small_a_r3_of_r2 (by decide) Collatz.RiseCapsR3.Cap8903.auxR2_8891_8909) (ValidSubRect3.joinS (by decide) ssl_4_3_s1 ssl_4_3_s2) sub_4_3_clamp

private theorem rect_4_4 : ValidRect3 8903 8929 5248 5248 true 896 896 true :=
  validRect3_of_alg_empty (by decide) (by decide)

private theorem dBandValid4 : ValidRect3 8903 8929 1 1 true 896 896 true := (ValidRect3.joinL (L_mid := 896) (by decide) rect_4_1 (ValidRect3.joinL (L_mid := 3840) (by decide) rect_4_2 (ValidRect3.joinL (L_mid := 5248) (by decide) rect_4_3 rect_4_4)))

private theorem allCutoffs : CertCutoffRange3 8903 8929 0 8903 := (CertCutoffRange3.join (CertCutoffRange3.join Collatz.RiseCapsR3.Cap8903.cutPart1 Collatz.RiseCapsR3.Cap8903.cutPart2) (CertCutoffRange3.join Collatz.RiseCapsR3.Cap8903.cutPart3 Collatz.RiseCapsR3.Cap8903.cutPart4))

private theorem allRects : ValidRect3 8903 8929 1 1 true 1 1 true := (ValidRect3.joinD (D_mid := 24) (by decide) dBandValid1 (ValidRect3.joinD (D_mid := 160) (by decide) dBandValid2 (ValidRect3.joinD (D_mid := 896) (by decide) dBandValid3 dBandValid4)))

theorem valid : RiseCap.Valid 3 8903 8929 :=
  validR3_of_cutoffs_and_rect allCutoffs allRects

end Collatz.RiseCapsR3.Cap8903
