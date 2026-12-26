import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 128 of 530 (96 runs). -/

namespace Collatz.Floor40.Part128

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  18, 50, 114, 10, 74, 90, 58, 122, 78, 46, 110, 30, 69, 37, 101, 13, 77, 45, 109, 29, 61, 125, 3,
  67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 27, 91, 59, 123, 7, 71, 103, 55, 15, 79, 47, 111, 31,
  95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  202, 218, 0, 208, 0, 204, 310, 327, 0, 0, 209, 207, 317, 0, 326, 320, 304, 0, 0, 308, 326, 431,
  0, 426, 223, 203, 0, 0, 306, 324, 210, 0, 208, 209, 218, 0, 211, 196, 0, 0, 311, 308, 211, 0,
  210, 0, 317, 311, 202, 0, 218, 399, 449, 0, 0, 308, 298, 204, 0, 195, 0, 204, 203, 315, 0, 318,
  405, 402, 0, 0, 306, 317, 202, 0, 199, 308, 293, 0, 0, 513, 488, 422, 0, 417, 415, 417, 0, 0,
  297, 307, 298, 0, 336, 206, 207, 0, 0, 204, 238, 310, 345, 0, 0, 215, 201, 406, 0, 414, 328, 331,
  0, 0, 205, 226, 307, 0, 299, 0, 228, 199, 0, 205, 197, 301, 332, 0, 0, 417, 406, 310, 0, 313,
  202, 205, 0, 0, 311, 298, 206, 0, 199, 213, 218, 0]

theorem paths_eq : openPaths subDepth (top 128) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 128) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 52 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 56 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 61 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 71 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 75 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 79 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 80 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 81 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 124 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 138 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 142 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 128) :=
  covered_of_runs (top_valid 128) paths_eq (by decide) (by decide)
    (fun i hi => a45 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part128
