import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 242 of 530 (96 runs). -/

namespace Collatz.Floor40.Part242

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 34, 98, 50, 114, 26, 90, 58, 70, 22, 86, 118, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 3,
  67, 35, 99, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 103, 23, 87, 55, 119, 15, 47,
  111, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 340, 306, 423, 407, 0, 0, 307, 317, 0, 215, 213, 303, 0, 303, 0, 312, 293, 215, 0, 209, 208,
  193, 0, 228, 211, 0, 204, 211, 0, 0, 314, 295, 211, 204, 0, 216, 0, 193, 314, 291, 0, 0, 241,
  230, 330, 0, 309, 405, 410, 0, 0, 308, 305, 206, 0, 207, 211, 226, 0, 0, 301, 299, 221, 233, 0,
  217, 0, 212, 306, 301, 0, 0, 313, 316, 413, 0, 412, 0, 230, 200, 302, 0, 305, 215, 198, 0, 0,
  310, 309, 209, 0, 219, 402, 432, 0, 0, 316, 304, 325, 0, 302, 393, 416, 0, 0, 500, 511, 411, 0,
  412, 197, 199, 0, 0, 334, 303, 201, 208, 0, 0, 215, 201, 322, 0, 315, 309, 298, 0, 0, 437, 401,
  242, 0, 213, 0, 227, 203, 313, 0, 294, 0, 218, 193]

theorem paths_eq : openPaths subDepth (top 242) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 242) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 18 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 70 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 74 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 88 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 94 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 98 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 101 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 103 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 106 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 121 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 131 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 138 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 142 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 242) :=
  covered_of_runs (top_valid 242) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part242
