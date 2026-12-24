import Collatz.MCyclesUnconditional

/-!
# Sharp two-rise bound below 2^843

The intervals here split the possible length of the first rise. The
attaining input has odd runs of lengths 426 and 425, separated by
three even steps.
-/
namespace Collatz.MCycles.FourRiseBounds

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option exponentiation.threshold 910
set_option Elab.async false

open Collatz.RiseCapsKernel

private theorem part1 : checkR2Range 843 851 0 210 = true := by decide +kernel
private theorem part2 : checkR2Range 843 851 210 420 = true := by decide +kernel
private theorem part3 : checkR2Range 843 851 420 630 = true := by decide +kernel
private theorem part4 : checkR2Range 843 851 630 843 = true := by decide +kernel

private theorem ranges : CertLegacyR2 843 851 0 843 :=
  .join (.join (.leaf part1) (.leaf part2)) (.join (.leaf part3) (.leaf part4))

theorem pair843 : RiseCap.Valid ⟨2,843,851⟩ :=
  (MCyclesUnconditional.mcycles_riseCap_valid_iff ..).mpr
    (RiseCaps.validRange2_to_valid (RiseCaps.CertLegacyR2.sound ranges))

def winner843 : ℕ :=
  56111132884069486018407959602640329656699117573803336555591814045885687408189151078784849838142852496952651018516716732589026863467392123323120485880906686921819643101514119743184663671733833304944843381055520935668167669285516460439240811500218215301119

theorem attained843 : winner843 % 2 = 1 ∧ winner843 < 2^843 ∧
    oddStepsInBlocks 2 winner843 = 851 := by
  have ho : winner843 % 2 = 1 := by decide +kernel
  refine ⟨ho, by decide +kernel, ?_⟩
  rw [MCyclesUnconditional.oddStepsInBlocks_eq_riseSum 2 ho]
  decide +kernel

end Collatz.MCycles.FourRiseBounds
