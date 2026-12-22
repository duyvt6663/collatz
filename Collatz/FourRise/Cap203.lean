import Collatz.FourRise.Grid203
import Collatz.FourRise.SliceSound

namespace Collatz.FourRise

open Slice.Size203 in
/-- The total over four consecutive rises is at most 223 for every odd start below 2^203. -/
theorem cap203 : Cap 203 223 :=
  Slice.sound (t := table) (r := 206) (D := 8) (g := 202) (zs := layers)
    ⟨by decide, by decide, by decide +kernel, by decide, by decide,
     by decide, by decide, by decide, by decide⟩
    inv firstTwo entry images grid

end Collatz.FourRise
