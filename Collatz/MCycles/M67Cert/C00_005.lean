import Collatz.MCycles.SimdPyramidKernel

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Collatz.MCycles.M67Cert.C00_005

open Collatz.MCycles.SimdPyramidKernel

private theorem s0 : checkTreeRange 24 14 6 41 49 501 502 0 0 = true := by decide +kernel
private theorem s1 : checkTreeRange 24 14 6 41 49 502 503 0 0 = true := by decide +kernel
private theorem s2 : checkTreeRange 24 14 6 41 49 503 504 0 0 = true := by decide +kernel
private theorem s3 : checkTreeRange 24 14 6 41 49 504 505 0 0 = true := by decide +kernel
private theorem s4 : checkTreeRange 24 14 6 41 49 505 506 0 0 = true := by decide +kernel
private theorem s5 : checkTreeRange 24 14 6 41 49 506 507 0 0 = true := by decide +kernel
private theorem s6 : checkTreeRange 24 14 6 41 49 507 508 0 0 = true := by decide +kernel
private theorem s7 : checkTreeRange 24 14 6 41 49 508 509 0 0 = true := by decide +kernel
private theorem s8 : checkTreeRange 24 14 6 41 49 509 510 0 0 = true := by decide +kernel
private theorem s9 : checkTreeRange 24 14 6 41 49 510 511 0 0 = true := by decide +kernel
private theorem s10 : checkTreeRange 24 14 6 41 49 511 512 0 0 = true := by decide +kernel

theorem part : CertTreeRange 24 14 6 41 49 0 0 501 512 :=
  (.join (.join (.join (.leaf s0) (.leaf s1)) (.join (.leaf s2) (.join (.leaf s3) (.leaf s4)))) (.join (.join (.leaf s5) (.join (.leaf s6) (.leaf s7))) (.join (.leaf s8) (.join (.leaf s9) (.leaf s10)))))

end Collatz.MCycles.M67Cert.C00_005
