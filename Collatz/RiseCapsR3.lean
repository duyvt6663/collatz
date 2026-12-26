import Collatz.RiseCapsR3.Cap1371.Complete
import Collatz.RiseCapsR3.Cap2228.Complete
import Collatz.RiseCapsR3.Cap3499.Complete
import Collatz.RiseCapsR3.Cap5582.Complete

/-!
# Four three-rise bounds, from 1,371 to 5,582 bits

`RiseCap.Valid 3 N B` says that every odd start below `2 ^ N` makes at most `B` odd steps in
three consecutive rise-and-fall blocks. This file collects the four bounds that
`Collatz.RiseCapsR3.Cap1371`, `Cap2228`, `Cap3499` and `Cap5582` certify with the static
engine of `Collatz.RiseCapsStaticR3`:

- `riseCap_3_1371_1390 : RiseCap.Valid 3 1371 1390`
- `riseCap_3_2228_2246 : RiseCap.Valid 3 2228 2246`
- `riseCap_3_3499_3519 : RiseCap.Valid 3 3499 3519`
- `riseCap_3_5582_5604 : RiseCap.Valid 3 5582 5604`

The tables of the bound files are marked `noncomputable`: the proofs read them through the
kernel only, and compiled code for them would be most of the build time.
-/

namespace Collatz.RiseCapsR3

open Collatz.RiseCaps

theorem riseCap_3_1371_1390 : RiseCap.Valid 3 1371 1390 := Cap1371.valid
theorem riseCap_3_2228_2246 : RiseCap.Valid 3 2228 2246 := Cap2228.valid
theorem riseCap_3_3499_3519 : RiseCap.Valid 3 3499 3519 := Cap3499.valid
theorem riseCap_3_5582_5604 : RiseCap.Valid 3 5582 5604 := Cap5582.valid

end Collatz.RiseCapsR3
