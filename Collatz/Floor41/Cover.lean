import Collatz.Floor41.Part000
import Collatz.Floor41.Part001
import Collatz.Floor41.Part002
import Collatz.Floor41.Part003
import Collatz.Floor41.Part004
import Collatz.Floor41.Part005
import Collatz.Floor41.Part006
import Collatz.Floor41.Part007
import Collatz.Floor41.Part008
import Collatz.Floor41.Part009
import Collatz.Floor41.Part010
import Collatz.Floor41.Part011
import Collatz.Floor41.Part012
import Collatz.Floor41.Part013
import Collatz.Floor41.Part014
import Collatz.Floor41.Part015
import Collatz.Floor41.Part016
import Collatz.Floor41.Part017
import Collatz.Floor41.Part018
import Collatz.Floor41.Part019
import Collatz.Floor41.Part020
import Collatz.Floor41.Part021
import Collatz.Floor41.Part022
import Collatz.Floor41.Part023
import Collatz.Floor41.Part024
import Collatz.Floor41.Part025
import Collatz.Floor41.Part026
import Collatz.Floor41.Part027
import Collatz.Floor41.Part028
import Collatz.Floor41.Part029
import Collatz.Floor41.Part030
import Collatz.Floor41.Part031
import Collatz.Floor41.Part032
import Collatz.Floor41.Part033
import Collatz.Floor41.Part034
import Collatz.Floor41.Part035
import Collatz.Floor41.Part036
import Collatz.Floor41.Part037
import Collatz.Floor41.Part038
import Collatz.Floor41.Part039
import Collatz.Floor41.Part040
import Collatz.Floor41.Part041
import Collatz.Floor41.Part042
import Collatz.Floor41.Part043
import Collatz.Floor41.Part044
import Collatz.Floor41.Part045
import Collatz.Floor41.Part046
import Collatz.Floor41.Part047
import Collatz.Floor41.Part048
import Collatz.Floor41.Part049
import Collatz.Floor41.Part050
import Collatz.Floor41.Part051
import Collatz.Floor41.Part052
import Collatz.Floor41.Part053
import Collatz.Floor41.Part054
import Collatz.Floor41.Part055
import Collatz.Floor41.Part056
import Collatz.Floor41.Part057
import Collatz.Floor41.Part058
import Collatz.Floor41.Part059
import Collatz.Floor41.Part060
import Collatz.Floor41.Part061
import Collatz.Floor41.Part062
import Collatz.Floor41.Part063
import Collatz.Floor41.Part064
import Collatz.Floor41.Part065
import Collatz.Floor41.Part066
import Collatz.Floor41.Part067
import Collatz.Floor41.Part068
import Collatz.Floor41.Part069
import Collatz.Floor41.Part070
import Collatz.Floor41.Part071
import Collatz.Floor41.Part072
import Collatz.Floor41.Part073
import Collatz.Floor41.Part074
import Collatz.Floor41.Part075
import Collatz.Floor41.Part076
import Collatz.Floor41.Part077
import Collatz.Floor41.Part078
import Collatz.Floor41.Part079
import Collatz.Floor41.Part080
import Collatz.Floor41.Part081
import Collatz.Floor41.Part082
import Collatz.Floor41.Part083
import Collatz.Floor41.Part084
import Collatz.Floor41.Part085
import Collatz.Floor41.Part086
import Collatz.Floor41.Part087
import Collatz.Floor41.Part088
import Collatz.Floor41.Part089
import Collatz.Floor41.Part090
import Collatz.Floor41.Part091
import Collatz.Floor41.Part092

/-!
# From the range below `2 ^ 40` to the range below `2 ^ 41`

Generated. Given the range below `2 ^ 40`, the 93 files `Collatz.Floor41.Part*` close the 93 open
nodes 9 levels below the root class `3 mod 4` with 67610 packed runs; this file joins them.
-/

namespace Collatz.Floor41

open Collatz.ResidueSieve Collatz.PackedSieve

theorem c0 (_ : VerifiedBelow bound0) : ∀ i < 0, SubtreeCovered bound (top i) := forall_lt_zero _
theorem c1 (hV : VerifiedBelow bound0) : ∀ i < 1, SubtreeCovered bound (top i) :=
  forall_lt_succ (c0 hV) (Part000.covered hV)
theorem c2 (hV : VerifiedBelow bound0) : ∀ i < 2, SubtreeCovered bound (top i) :=
  forall_lt_succ (c1 hV) (Part001.covered hV)
theorem c3 (hV : VerifiedBelow bound0) : ∀ i < 3, SubtreeCovered bound (top i) :=
  forall_lt_succ (c2 hV) (Part002.covered hV)
theorem c4 (hV : VerifiedBelow bound0) : ∀ i < 4, SubtreeCovered bound (top i) :=
  forall_lt_succ (c3 hV) (Part003.covered hV)
theorem c5 (hV : VerifiedBelow bound0) : ∀ i < 5, SubtreeCovered bound (top i) :=
  forall_lt_succ (c4 hV) (Part004.covered hV)
theorem c6 (hV : VerifiedBelow bound0) : ∀ i < 6, SubtreeCovered bound (top i) :=
  forall_lt_succ (c5 hV) (Part005.covered hV)
theorem c7 (hV : VerifiedBelow bound0) : ∀ i < 7, SubtreeCovered bound (top i) :=
  forall_lt_succ (c6 hV) (Part006.covered hV)
theorem c8 (hV : VerifiedBelow bound0) : ∀ i < 8, SubtreeCovered bound (top i) :=
  forall_lt_succ (c7 hV) (Part007.covered hV)
theorem c9 (hV : VerifiedBelow bound0) : ∀ i < 9, SubtreeCovered bound (top i) :=
  forall_lt_succ (c8 hV) (Part008.covered hV)
theorem c10 (hV : VerifiedBelow bound0) : ∀ i < 10, SubtreeCovered bound (top i) :=
  forall_lt_succ (c9 hV) (Part009.covered hV)
theorem c11 (hV : VerifiedBelow bound0) : ∀ i < 11, SubtreeCovered bound (top i) :=
  forall_lt_succ (c10 hV) (Part010.covered hV)
theorem c12 (hV : VerifiedBelow bound0) : ∀ i < 12, SubtreeCovered bound (top i) :=
  forall_lt_succ (c11 hV) (Part011.covered hV)
theorem c13 (hV : VerifiedBelow bound0) : ∀ i < 13, SubtreeCovered bound (top i) :=
  forall_lt_succ (c12 hV) (Part012.covered hV)
theorem c14 (hV : VerifiedBelow bound0) : ∀ i < 14, SubtreeCovered bound (top i) :=
  forall_lt_succ (c13 hV) (Part013.covered hV)
theorem c15 (hV : VerifiedBelow bound0) : ∀ i < 15, SubtreeCovered bound (top i) :=
  forall_lt_succ (c14 hV) (Part014.covered hV)
theorem c16 (hV : VerifiedBelow bound0) : ∀ i < 16, SubtreeCovered bound (top i) :=
  forall_lt_succ (c15 hV) (Part015.covered hV)
theorem c17 (hV : VerifiedBelow bound0) : ∀ i < 17, SubtreeCovered bound (top i) :=
  forall_lt_succ (c16 hV) (Part016.covered hV)
theorem c18 (hV : VerifiedBelow bound0) : ∀ i < 18, SubtreeCovered bound (top i) :=
  forall_lt_succ (c17 hV) (Part017.covered hV)
theorem c19 (hV : VerifiedBelow bound0) : ∀ i < 19, SubtreeCovered bound (top i) :=
  forall_lt_succ (c18 hV) (Part018.covered hV)
theorem c20 (hV : VerifiedBelow bound0) : ∀ i < 20, SubtreeCovered bound (top i) :=
  forall_lt_succ (c19 hV) (Part019.covered hV)
theorem c21 (hV : VerifiedBelow bound0) : ∀ i < 21, SubtreeCovered bound (top i) :=
  forall_lt_succ (c20 hV) (Part020.covered hV)
theorem c22 (hV : VerifiedBelow bound0) : ∀ i < 22, SubtreeCovered bound (top i) :=
  forall_lt_succ (c21 hV) (Part021.covered hV)
theorem c23 (hV : VerifiedBelow bound0) : ∀ i < 23, SubtreeCovered bound (top i) :=
  forall_lt_succ (c22 hV) (Part022.covered hV)
theorem c24 (hV : VerifiedBelow bound0) : ∀ i < 24, SubtreeCovered bound (top i) :=
  forall_lt_succ (c23 hV) (Part023.covered hV)
theorem c25 (hV : VerifiedBelow bound0) : ∀ i < 25, SubtreeCovered bound (top i) :=
  forall_lt_succ (c24 hV) (Part024.covered hV)
theorem c26 (hV : VerifiedBelow bound0) : ∀ i < 26, SubtreeCovered bound (top i) :=
  forall_lt_succ (c25 hV) (Part025.covered hV)
theorem c27 (hV : VerifiedBelow bound0) : ∀ i < 27, SubtreeCovered bound (top i) :=
  forall_lt_succ (c26 hV) (Part026.covered hV)
theorem c28 (hV : VerifiedBelow bound0) : ∀ i < 28, SubtreeCovered bound (top i) :=
  forall_lt_succ (c27 hV) (Part027.covered hV)
theorem c29 (hV : VerifiedBelow bound0) : ∀ i < 29, SubtreeCovered bound (top i) :=
  forall_lt_succ (c28 hV) (Part028.covered hV)
theorem c30 (hV : VerifiedBelow bound0) : ∀ i < 30, SubtreeCovered bound (top i) :=
  forall_lt_succ (c29 hV) (Part029.covered hV)
theorem c31 (hV : VerifiedBelow bound0) : ∀ i < 31, SubtreeCovered bound (top i) :=
  forall_lt_succ (c30 hV) (Part030.covered hV)
theorem c32 (hV : VerifiedBelow bound0) : ∀ i < 32, SubtreeCovered bound (top i) :=
  forall_lt_succ (c31 hV) (Part031.covered hV)
theorem c33 (hV : VerifiedBelow bound0) : ∀ i < 33, SubtreeCovered bound (top i) :=
  forall_lt_succ (c32 hV) (Part032.covered hV)
theorem c34 (hV : VerifiedBelow bound0) : ∀ i < 34, SubtreeCovered bound (top i) :=
  forall_lt_succ (c33 hV) (Part033.covered hV)
theorem c35 (hV : VerifiedBelow bound0) : ∀ i < 35, SubtreeCovered bound (top i) :=
  forall_lt_succ (c34 hV) (Part034.covered hV)
theorem c36 (hV : VerifiedBelow bound0) : ∀ i < 36, SubtreeCovered bound (top i) :=
  forall_lt_succ (c35 hV) (Part035.covered hV)
theorem c37 (hV : VerifiedBelow bound0) : ∀ i < 37, SubtreeCovered bound (top i) :=
  forall_lt_succ (c36 hV) (Part036.covered hV)
theorem c38 (hV : VerifiedBelow bound0) : ∀ i < 38, SubtreeCovered bound (top i) :=
  forall_lt_succ (c37 hV) (Part037.covered hV)
theorem c39 (hV : VerifiedBelow bound0) : ∀ i < 39, SubtreeCovered bound (top i) :=
  forall_lt_succ (c38 hV) (Part038.covered hV)
theorem c40 (hV : VerifiedBelow bound0) : ∀ i < 40, SubtreeCovered bound (top i) :=
  forall_lt_succ (c39 hV) (Part039.covered hV)
theorem c41 (hV : VerifiedBelow bound0) : ∀ i < 41, SubtreeCovered bound (top i) :=
  forall_lt_succ (c40 hV) (Part040.covered hV)
theorem c42 (hV : VerifiedBelow bound0) : ∀ i < 42, SubtreeCovered bound (top i) :=
  forall_lt_succ (c41 hV) (Part041.covered hV)
theorem c43 (hV : VerifiedBelow bound0) : ∀ i < 43, SubtreeCovered bound (top i) :=
  forall_lt_succ (c42 hV) (Part042.covered hV)
theorem c44 (hV : VerifiedBelow bound0) : ∀ i < 44, SubtreeCovered bound (top i) :=
  forall_lt_succ (c43 hV) (Part043.covered hV)
theorem c45 (hV : VerifiedBelow bound0) : ∀ i < 45, SubtreeCovered bound (top i) :=
  forall_lt_succ (c44 hV) (Part044.covered hV)
theorem c46 (hV : VerifiedBelow bound0) : ∀ i < 46, SubtreeCovered bound (top i) :=
  forall_lt_succ (c45 hV) (Part045.covered hV)
theorem c47 (hV : VerifiedBelow bound0) : ∀ i < 47, SubtreeCovered bound (top i) :=
  forall_lt_succ (c46 hV) (Part046.covered hV)
theorem c48 (hV : VerifiedBelow bound0) : ∀ i < 48, SubtreeCovered bound (top i) :=
  forall_lt_succ (c47 hV) (Part047.covered hV)
theorem c49 (hV : VerifiedBelow bound0) : ∀ i < 49, SubtreeCovered bound (top i) :=
  forall_lt_succ (c48 hV) (Part048.covered hV)
theorem c50 (hV : VerifiedBelow bound0) : ∀ i < 50, SubtreeCovered bound (top i) :=
  forall_lt_succ (c49 hV) (Part049.covered hV)
theorem c51 (hV : VerifiedBelow bound0) : ∀ i < 51, SubtreeCovered bound (top i) :=
  forall_lt_succ (c50 hV) (Part050.covered hV)
theorem c52 (hV : VerifiedBelow bound0) : ∀ i < 52, SubtreeCovered bound (top i) :=
  forall_lt_succ (c51 hV) (Part051.covered hV)
theorem c53 (hV : VerifiedBelow bound0) : ∀ i < 53, SubtreeCovered bound (top i) :=
  forall_lt_succ (c52 hV) (Part052.covered hV)
theorem c54 (hV : VerifiedBelow bound0) : ∀ i < 54, SubtreeCovered bound (top i) :=
  forall_lt_succ (c53 hV) (Part053.covered hV)
theorem c55 (hV : VerifiedBelow bound0) : ∀ i < 55, SubtreeCovered bound (top i) :=
  forall_lt_succ (c54 hV) (Part054.covered hV)
theorem c56 (hV : VerifiedBelow bound0) : ∀ i < 56, SubtreeCovered bound (top i) :=
  forall_lt_succ (c55 hV) (Part055.covered hV)
theorem c57 (hV : VerifiedBelow bound0) : ∀ i < 57, SubtreeCovered bound (top i) :=
  forall_lt_succ (c56 hV) (Part056.covered hV)
theorem c58 (hV : VerifiedBelow bound0) : ∀ i < 58, SubtreeCovered bound (top i) :=
  forall_lt_succ (c57 hV) (Part057.covered hV)
theorem c59 (hV : VerifiedBelow bound0) : ∀ i < 59, SubtreeCovered bound (top i) :=
  forall_lt_succ (c58 hV) (Part058.covered hV)
theorem c60 (hV : VerifiedBelow bound0) : ∀ i < 60, SubtreeCovered bound (top i) :=
  forall_lt_succ (c59 hV) (Part059.covered hV)
theorem c61 (hV : VerifiedBelow bound0) : ∀ i < 61, SubtreeCovered bound (top i) :=
  forall_lt_succ (c60 hV) (Part060.covered hV)
theorem c62 (hV : VerifiedBelow bound0) : ∀ i < 62, SubtreeCovered bound (top i) :=
  forall_lt_succ (c61 hV) (Part061.covered hV)
theorem c63 (hV : VerifiedBelow bound0) : ∀ i < 63, SubtreeCovered bound (top i) :=
  forall_lt_succ (c62 hV) (Part062.covered hV)
theorem c64 (hV : VerifiedBelow bound0) : ∀ i < 64, SubtreeCovered bound (top i) :=
  forall_lt_succ (c63 hV) (Part063.covered hV)
theorem c65 (hV : VerifiedBelow bound0) : ∀ i < 65, SubtreeCovered bound (top i) :=
  forall_lt_succ (c64 hV) (Part064.covered hV)
theorem c66 (hV : VerifiedBelow bound0) : ∀ i < 66, SubtreeCovered bound (top i) :=
  forall_lt_succ (c65 hV) (Part065.covered hV)
theorem c67 (hV : VerifiedBelow bound0) : ∀ i < 67, SubtreeCovered bound (top i) :=
  forall_lt_succ (c66 hV) (Part066.covered hV)
theorem c68 (hV : VerifiedBelow bound0) : ∀ i < 68, SubtreeCovered bound (top i) :=
  forall_lt_succ (c67 hV) (Part067.covered hV)
theorem c69 (hV : VerifiedBelow bound0) : ∀ i < 69, SubtreeCovered bound (top i) :=
  forall_lt_succ (c68 hV) (Part068.covered hV)
theorem c70 (hV : VerifiedBelow bound0) : ∀ i < 70, SubtreeCovered bound (top i) :=
  forall_lt_succ (c69 hV) (Part069.covered hV)
theorem c71 (hV : VerifiedBelow bound0) : ∀ i < 71, SubtreeCovered bound (top i) :=
  forall_lt_succ (c70 hV) (Part070.covered hV)
theorem c72 (hV : VerifiedBelow bound0) : ∀ i < 72, SubtreeCovered bound (top i) :=
  forall_lt_succ (c71 hV) (Part071.covered hV)
theorem c73 (hV : VerifiedBelow bound0) : ∀ i < 73, SubtreeCovered bound (top i) :=
  forall_lt_succ (c72 hV) (Part072.covered hV)
theorem c74 (hV : VerifiedBelow bound0) : ∀ i < 74, SubtreeCovered bound (top i) :=
  forall_lt_succ (c73 hV) (Part073.covered hV)
theorem c75 (hV : VerifiedBelow bound0) : ∀ i < 75, SubtreeCovered bound (top i) :=
  forall_lt_succ (c74 hV) (Part074.covered hV)
theorem c76 (hV : VerifiedBelow bound0) : ∀ i < 76, SubtreeCovered bound (top i) :=
  forall_lt_succ (c75 hV) (Part075.covered hV)
theorem c77 (hV : VerifiedBelow bound0) : ∀ i < 77, SubtreeCovered bound (top i) :=
  forall_lt_succ (c76 hV) (Part076.covered hV)
theorem c78 (hV : VerifiedBelow bound0) : ∀ i < 78, SubtreeCovered bound (top i) :=
  forall_lt_succ (c77 hV) (Part077.covered hV)
theorem c79 (hV : VerifiedBelow bound0) : ∀ i < 79, SubtreeCovered bound (top i) :=
  forall_lt_succ (c78 hV) (Part078.covered hV)
theorem c80 (hV : VerifiedBelow bound0) : ∀ i < 80, SubtreeCovered bound (top i) :=
  forall_lt_succ (c79 hV) (Part079.covered hV)
theorem c81 (hV : VerifiedBelow bound0) : ∀ i < 81, SubtreeCovered bound (top i) :=
  forall_lt_succ (c80 hV) (Part080.covered hV)
theorem c82 (hV : VerifiedBelow bound0) : ∀ i < 82, SubtreeCovered bound (top i) :=
  forall_lt_succ (c81 hV) (Part081.covered hV)
theorem c83 (hV : VerifiedBelow bound0) : ∀ i < 83, SubtreeCovered bound (top i) :=
  forall_lt_succ (c82 hV) (Part082.covered hV)
theorem c84 (hV : VerifiedBelow bound0) : ∀ i < 84, SubtreeCovered bound (top i) :=
  forall_lt_succ (c83 hV) (Part083.covered hV)
theorem c85 (hV : VerifiedBelow bound0) : ∀ i < 85, SubtreeCovered bound (top i) :=
  forall_lt_succ (c84 hV) (Part084.covered hV)
theorem c86 (hV : VerifiedBelow bound0) : ∀ i < 86, SubtreeCovered bound (top i) :=
  forall_lt_succ (c85 hV) (Part085.covered hV)
theorem c87 (hV : VerifiedBelow bound0) : ∀ i < 87, SubtreeCovered bound (top i) :=
  forall_lt_succ (c86 hV) (Part086.covered hV)
theorem c88 (hV : VerifiedBelow bound0) : ∀ i < 88, SubtreeCovered bound (top i) :=
  forall_lt_succ (c87 hV) (Part087.covered hV)
theorem c89 (hV : VerifiedBelow bound0) : ∀ i < 89, SubtreeCovered bound (top i) :=
  forall_lt_succ (c88 hV) (Part088.covered hV)
theorem c90 (hV : VerifiedBelow bound0) : ∀ i < 90, SubtreeCovered bound (top i) :=
  forall_lt_succ (c89 hV) (Part089.covered hV)
theorem c91 (hV : VerifiedBelow bound0) : ∀ i < 91, SubtreeCovered bound (top i) :=
  forall_lt_succ (c90 hV) (Part090.covered hV)
theorem c92 (hV : VerifiedBelow bound0) : ∀ i < 92, SubtreeCovered bound (top i) :=
  forall_lt_succ (c91 hV) (Part091.covered hV)
theorem c93 (hV : VerifiedBelow bound0) : ∀ i < 93, SubtreeCovered bound (top i) :=
  forall_lt_succ (c92 hV) (Part092.covered hV)

theorem root_covered (hV : VerifiedBelow bound0) : SubtreeCovered bound rootNode :=
  covered_of_paths rootNode_valid topPaths_eq
    (fun i hi => c93 hV i (Nat.lt_of_lt_of_eq hi topPaths_len))

/-- If every positive integer below `2 ^ 40` reaches one, so does every positive integer below
`2 ^ 41`: the members from `2 ^ 40` on are followed by kernel computation. -/
theorem verifiedBelow_of_floor (hV : VerifiedBelow (2 ^ 40)) : VerifiedBelow (2 ^ 41) :=
  verifiedBelow_of_rootCovered (root_covered hV)

end Collatz.Floor41
