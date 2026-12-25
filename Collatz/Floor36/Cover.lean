import Collatz.Floor36.Part000
import Collatz.Floor36.Part001
import Collatz.Floor36.Part002
import Collatz.Floor36.Part003
import Collatz.Floor36.Part004
import Collatz.Floor36.Part005
import Collatz.Floor36.Part006
import Collatz.Floor36.Part007
import Collatz.Floor36.Part008
import Collatz.Floor36.Part009
import Collatz.Floor36.Part010
import Collatz.Floor36.Part011
import Collatz.Floor36.Part012
import Collatz.Floor36.Part013
import Collatz.Floor36.Part014
import Collatz.Floor36.Part015
import Collatz.Floor36.Part016
import Collatz.Floor36.Part017
import Collatz.Floor36.Part018
import Collatz.Floor36.Part019
import Collatz.Floor36.Part020
import Collatz.Floor36.Part021
import Collatz.Floor36.Part022
import Collatz.Floor36.Part023
import Collatz.Floor36.Part024
import Collatz.Floor36.Part025
import Collatz.Floor36.Part026
import Collatz.Floor36.Part027
import Collatz.Floor36.Part028
import Collatz.Floor36.Part029
import Collatz.Floor36.Part030
import Collatz.Floor36.Part031
import Collatz.Floor36.Part032
import Collatz.Floor36.Part033
import Collatz.Floor36.Part034
import Collatz.Floor36.Part035
import Collatz.Floor36.Part036
import Collatz.Floor36.Part037
import Collatz.Floor36.Part038
import Collatz.Floor36.Part039
import Collatz.Floor36.Part040
import Collatz.Floor36.Part041
import Collatz.Floor36.Part042
import Collatz.Floor36.Part043
import Collatz.Floor36.Part044
import Collatz.Floor36.Part045
import Collatz.Floor36.Part046
import Collatz.Floor36.Part047
import Collatz.Floor36.Part048
import Collatz.Floor36.Part049
import Collatz.Floor36.Part050
import Collatz.Floor36.Part051

/-!
# Every positive integer below `2 ^ 36` reaches one

Generated. The 52 files `Collatz.Floor36.Part*` close the 52 open nodes 8 levels below
the root class `3 mod 4` with 6222 packed runs; this file joins them.
-/

namespace Collatz.Floor36

open Collatz.ResidueSieve Collatz.PackedSieve

theorem c0 : ∀ i < 0, SubtreeCovered bound (top i) := forall_lt_zero _
theorem c1 : ∀ i < 1, SubtreeCovered bound (top i) := forall_lt_succ c0 Part000.covered
theorem c2 : ∀ i < 2, SubtreeCovered bound (top i) := forall_lt_succ c1 Part001.covered
theorem c3 : ∀ i < 3, SubtreeCovered bound (top i) := forall_lt_succ c2 Part002.covered
theorem c4 : ∀ i < 4, SubtreeCovered bound (top i) := forall_lt_succ c3 Part003.covered
theorem c5 : ∀ i < 5, SubtreeCovered bound (top i) := forall_lt_succ c4 Part004.covered
theorem c6 : ∀ i < 6, SubtreeCovered bound (top i) := forall_lt_succ c5 Part005.covered
theorem c7 : ∀ i < 7, SubtreeCovered bound (top i) := forall_lt_succ c6 Part006.covered
theorem c8 : ∀ i < 8, SubtreeCovered bound (top i) := forall_lt_succ c7 Part007.covered
theorem c9 : ∀ i < 9, SubtreeCovered bound (top i) := forall_lt_succ c8 Part008.covered
theorem c10 : ∀ i < 10, SubtreeCovered bound (top i) := forall_lt_succ c9 Part009.covered
theorem c11 : ∀ i < 11, SubtreeCovered bound (top i) := forall_lt_succ c10 Part010.covered
theorem c12 : ∀ i < 12, SubtreeCovered bound (top i) := forall_lt_succ c11 Part011.covered
theorem c13 : ∀ i < 13, SubtreeCovered bound (top i) := forall_lt_succ c12 Part012.covered
theorem c14 : ∀ i < 14, SubtreeCovered bound (top i) := forall_lt_succ c13 Part013.covered
theorem c15 : ∀ i < 15, SubtreeCovered bound (top i) := forall_lt_succ c14 Part014.covered
theorem c16 : ∀ i < 16, SubtreeCovered bound (top i) := forall_lt_succ c15 Part015.covered
theorem c17 : ∀ i < 17, SubtreeCovered bound (top i) := forall_lt_succ c16 Part016.covered
theorem c18 : ∀ i < 18, SubtreeCovered bound (top i) := forall_lt_succ c17 Part017.covered
theorem c19 : ∀ i < 19, SubtreeCovered bound (top i) := forall_lt_succ c18 Part018.covered
theorem c20 : ∀ i < 20, SubtreeCovered bound (top i) := forall_lt_succ c19 Part019.covered
theorem c21 : ∀ i < 21, SubtreeCovered bound (top i) := forall_lt_succ c20 Part020.covered
theorem c22 : ∀ i < 22, SubtreeCovered bound (top i) := forall_lt_succ c21 Part021.covered
theorem c23 : ∀ i < 23, SubtreeCovered bound (top i) := forall_lt_succ c22 Part022.covered
theorem c24 : ∀ i < 24, SubtreeCovered bound (top i) := forall_lt_succ c23 Part023.covered
theorem c25 : ∀ i < 25, SubtreeCovered bound (top i) := forall_lt_succ c24 Part024.covered
theorem c26 : ∀ i < 26, SubtreeCovered bound (top i) := forall_lt_succ c25 Part025.covered
theorem c27 : ∀ i < 27, SubtreeCovered bound (top i) := forall_lt_succ c26 Part026.covered
theorem c28 : ∀ i < 28, SubtreeCovered bound (top i) := forall_lt_succ c27 Part027.covered
theorem c29 : ∀ i < 29, SubtreeCovered bound (top i) := forall_lt_succ c28 Part028.covered
theorem c30 : ∀ i < 30, SubtreeCovered bound (top i) := forall_lt_succ c29 Part029.covered
theorem c31 : ∀ i < 31, SubtreeCovered bound (top i) := forall_lt_succ c30 Part030.covered
theorem c32 : ∀ i < 32, SubtreeCovered bound (top i) := forall_lt_succ c31 Part031.covered
theorem c33 : ∀ i < 33, SubtreeCovered bound (top i) := forall_lt_succ c32 Part032.covered
theorem c34 : ∀ i < 34, SubtreeCovered bound (top i) := forall_lt_succ c33 Part033.covered
theorem c35 : ∀ i < 35, SubtreeCovered bound (top i) := forall_lt_succ c34 Part034.covered
theorem c36 : ∀ i < 36, SubtreeCovered bound (top i) := forall_lt_succ c35 Part035.covered
theorem c37 : ∀ i < 37, SubtreeCovered bound (top i) := forall_lt_succ c36 Part036.covered
theorem c38 : ∀ i < 38, SubtreeCovered bound (top i) := forall_lt_succ c37 Part037.covered
theorem c39 : ∀ i < 39, SubtreeCovered bound (top i) := forall_lt_succ c38 Part038.covered
theorem c40 : ∀ i < 40, SubtreeCovered bound (top i) := forall_lt_succ c39 Part039.covered
theorem c41 : ∀ i < 41, SubtreeCovered bound (top i) := forall_lt_succ c40 Part040.covered
theorem c42 : ∀ i < 42, SubtreeCovered bound (top i) := forall_lt_succ c41 Part041.covered
theorem c43 : ∀ i < 43, SubtreeCovered bound (top i) := forall_lt_succ c42 Part042.covered
theorem c44 : ∀ i < 44, SubtreeCovered bound (top i) := forall_lt_succ c43 Part043.covered
theorem c45 : ∀ i < 45, SubtreeCovered bound (top i) := forall_lt_succ c44 Part044.covered
theorem c46 : ∀ i < 46, SubtreeCovered bound (top i) := forall_lt_succ c45 Part045.covered
theorem c47 : ∀ i < 47, SubtreeCovered bound (top i) := forall_lt_succ c46 Part046.covered
theorem c48 : ∀ i < 48, SubtreeCovered bound (top i) := forall_lt_succ c47 Part047.covered
theorem c49 : ∀ i < 49, SubtreeCovered bound (top i) := forall_lt_succ c48 Part048.covered
theorem c50 : ∀ i < 50, SubtreeCovered bound (top i) := forall_lt_succ c49 Part049.covered
theorem c51 : ∀ i < 51, SubtreeCovered bound (top i) := forall_lt_succ c50 Part050.covered
theorem c52 : ∀ i < 52, SubtreeCovered bound (top i) := forall_lt_succ c51 Part051.covered

theorem root_covered : SubtreeCovered bound rootNode :=
  covered_of_paths rootNode_valid topPaths_eq
    (fun i hi => c52 i (Nat.lt_of_lt_of_eq hi topPaths_len))

/-- Every positive integer below `2 ^ 36` reaches one, by kernel computation alone. -/
theorem verifiedBelow_2pow36 : VerifiedBelow (2 ^ 36) :=
  verifiedBelow_of_rootCovered root_covered

end Collatz.Floor36
