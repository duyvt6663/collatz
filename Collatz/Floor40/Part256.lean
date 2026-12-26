import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 256 of 530 (96 runs). -/

namespace Collatz.Floor40.Part256

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 76,
  28, 92, 124, 2, 66, 34, 98, 18, 82, 50, 90, 58, 122, 3, 67, 99, 51, 7, 71, 39, 15, 79, 111, 31,
  95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 207, 200, 328, 0, 319, 206, 206, 0, 0, 305, 320, 404, 0, 429, 316, 296, 0, 0, 201, 208, 322,
  0, 318, 455, 400, 0, 0, 492, 517, 410, 0, 413, 409, 432, 0, 0, 297, 324, 213, 0, 210, 314, 317,
  0, 0, 201, 225, 293, 0, 312, 323, 300, 0, 0, 418, 408, 224, 206, 0, 0, 325, 324, 239, 0, 208, 0,
  224, 202, 0, 209, 198, 340, 0, 314, 0, 204, 198, 314, 0, 293, 413, 408, 0, 0, 313, 299, 220, 0,
  209, 310, 328, 0, 0, 212, 211, 203, 0, 212, 199, 210, 0, 0, 339, 305, 202, 0, 199, 217, 202, 0,
  0, 300, 310, 201, 207, 0, 209, 230, 0, 0, 302, 321, 218, 0, 213, 208, 219, 0, 402, 413, 0, 0,
  300, 304, 298, 320, 0, 0, 213, 212, 321, 0, 304]

theorem paths_eq : openPaths subDepth (top 256) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 256) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 29 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 30 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 32 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 34 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 42 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 58 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 62 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 82 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 86 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 105 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 113 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 126 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 129 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 134 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 136 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 141 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 256) :=
  covered_of_runs (top_valid 256) paths_eq (by decide) (by decide)
    (fun i hi => a45 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part256
