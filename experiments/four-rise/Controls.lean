import Collatz.FourRise

/-! Small positive and negative controls for the kernel evaluator. -/
namespace Collatz.FourRise.Controls

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def good := fourData% 10 16 10 3
noncomputable def low := fourData% 10 15 9 3
noncomputable def missing := { good with present := 0 }

example : Cap 10 16 :=
  search_sound (t := good) (r := 8)
    ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩
    (region_of_search (by decide +kernel))

example : Valid low 10 15 8 :=
  ⟨by decide, by decide, by decide, by decide +kernel, by decide +kernel⟩

example : search low 10 15 8 0 100 = false := by decide +kernel
example : checkKeys missing 28 18 8 = false := by decide +kernel
example : checkInv { good with inv := 0 } 28 18 = false := by decide +kernel

-- A tiny in-kernel evaluation of the executable checker, with a single
-- bin so that extra entries are present. The candidate keys include zero.
private def tiny : Stream.Table :=
  let inv := (List.range 13).map fun i => (2*174763)^i % 2^18
  let keys := (List.range 10).flatMap fun j =>
    let b := j+3
    (List.range (13-b)).map fun e => (inv[b]! * (2^(e+1)-1)) % 2^13
  ⟨inv.toArray, ⟨#[255]⟩, #[0 :: keys], 3⟩

example : Cap 5 11 :=
  Stream.check_sound (t := tiny) (r := 10) (by decide +kernel)
example : Stream.check { tiny with flags := ⟨#[0]⟩ } 5 11 10 = false := by decide +kernel

end Collatz.FourRise.Controls
