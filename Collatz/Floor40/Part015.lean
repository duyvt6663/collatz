import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 15 of 530 (96 runs). -/

namespace Collatz.Floor40.Part015

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 66, 98, 18, 82, 26, 58, 122, 38, 86, 54, 118, 5, 69, 37, 21, 85, 53, 117, 77, 45, 109, 3, 67,
  35, 99, 19, 83, 51, 11, 75, 43, 107, 27, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79, 111,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  399, 407, 0, 0, 308, 313, 318, 309, 0, 0, 208, 219, 305, 0, 300, 223, 215, 0, 202, 0, 237, 300,
  310, 0, 200, 195, 0, 214, 211, 0, 0, 296, 299, 223, 0, 209, 310, 300, 0, 0, 205, 210, 198, 0,
  205, 0, 301, 350, 208, 0, 210, 411, 408, 0, 0, 313, 319, 212, 199, 0, 0, 308, 299, 201, 0, 198,
  0, 324, 302, 404, 0, 418, 305, 313, 0, 0, 203, 219, 308, 0, 305, 223, 203, 0, 0, 194, 208, 416,
  417, 0, 0, 330, 306, 209, 0, 207, 310, 304, 0, 0, 510, 492, 410, 0, 420, 411, 408, 0, 0, 314,
  314, 213, 217, 0, 0, 302, 299, 197, 0, 209, 306, 299, 0, 0, 407, 419, 302, 0, 313, 207, 216, 0,
  0, 207, 207, 308, 0, 324, 0, 200, 208, 0, 199, 205]

theorem paths_eq : openPaths subDepth (top 15) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 15) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 86 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 88 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 92 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 96 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 100 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 101 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 102 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 121 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 137 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 142 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 15) :=
  covered_of_runs (top_valid 15) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part015
