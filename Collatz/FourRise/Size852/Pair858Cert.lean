import Collatz.RiseCapsKernel

namespace Collatz.FourRise.Dyadic.Run852
open Collatz.RiseCapsKernel

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 2000
set_option Elab.async false

private theorem p858_1 : checkR2Range 858 867 0 215 = true := by decide +kernel
private theorem p858_2 : checkR2Range 858 867 215 430 = true := by decide +kernel
private theorem p858_3 : checkR2Range 858 867 430 645 = true := by decide +kernel
private theorem p858_4 : checkR2Range 858 867 645 858 = true := by decide +kernel

theorem certPair858 : CertLegacyR2 858 867 0 858 :=
  .join (.join (.leaf p858_1) (.leaf p858_2)) (.join (.leaf p858_3) (.leaf p858_4))

end Collatz.FourRise.Dyadic.Run852
