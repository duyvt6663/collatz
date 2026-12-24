import Collatz.Floor36.Cover

/-!
# The verified range below `2 ^ 36`

`Collatz.Floor36.verifiedBelow_2pow36 : VerifiedBelow (2 ^ 36)`, by kernel computation alone.

The root class `3 mod 4` of `Collatz.ResidueSieve` is covered by 3,111 nodes that neither the
direct test nor one of the twelve joins closes (`Collatz.PackedSieve.openPaths`). Each has
`2 ^ 19` members below `2 ^ 36`. Those whose start is `2 mod 3` join a smaller start at once. The
others are followed by packed runs (`Collatz.PackedSieve.check`): 4,096 members side by side in
one natural number, each lane taking the next member of its block when the one it follows has
fallen below its start. `Collatz.Floor36.Defs` holds the parameters, the files
`Collatz.Floor36.Part*` hold the 6,222 runs, and `Collatz.Floor36.Cover` joins them.

The files of this folder are generated; `experiments/packed-sieve/README.md` says how.
-/
