import Collatz.Floor40.Cover

/-!
# The verified range below `2 ^ 40`

`Collatz.Floor40.verifiedBelow_2pow40 : VerifiedBelow (2 ^ 40)`, by kernel computation alone.

The root class `3 mod 4` of `Collatz.ResidueSieve` is covered by 35,527 nodes that neither the
direct test nor one of the twelve joins closes (`Collatz.PackedSieve.openPaths`). Each has
`2 ^ 19` members below `2 ^ 40`. Those whose start is `2 mod 3` join a smaller start at once. The
others are followed by packed runs (`Collatz.PackedSieve.check`): 4,096 members side by side in
one natural number, 83 bits each. `Collatz.Floor40.Defs` holds the parameters, the 530 files
`Collatz.Floor40.Part*` hold the 71,310 runs, and `Collatz.Floor40.Cover` joins them.

The files of this folder are generated in the same way as those of `Collatz.Floor36`.
-/
