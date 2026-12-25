import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 147 of 530 (96 runs). -/

namespace Collatz.Floor40.Part147

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  10, 74, 106, 58, 38, 102, 22, 86, 118, 14, 78, 46, 1, 65, 97, 9, 73, 41, 105, 25, 89, 57, 3, 35,
  99, 83, 11, 75, 43, 107, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 220, 220, 316, 0, 300, 0, 199, 202, 0, 226, 209, 207, 0, 202, 314, 308, 0, 0, 417, 428, 316,
  0, 308, 0, 314, 343, 340, 0, 311, 218, 208, 0, 0, 219, 213, 0, 212, 204, 310, 0, 311, 0, 211,
  205, 317, 305, 0, 0, 423, 413, 296, 0, 309, 200, 215, 0, 0, 297, 306, 205, 0, 208, 205, 203, 0,
  201, 203, 0, 211, 0, 204, 326, 302, 0, 216, 0, 200, 205, 0, 206, 302, 305, 0, 0, 312, 326, 408,
  0, 419, 0, 197, 201, 323, 0, 292, 211, 215, 0, 205, 0, 208, 310, 298, 0, 0, 200, 224, 303, 0,
  299, 417, 440, 0, 0, 294, 304, 202, 0, 209, 331, 305, 0, 0, 395, 422, 493, 0, 510, 403, 413, 0,
  0, 399, 412, 298, 0, 303, 212, 223, 0, 0, 307, 298]

theorem paths_eq : openPaths subDepth (top 147) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 147) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 78 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 82 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 86 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 92 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 99 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 103 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 108 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 111 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 112 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 116 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 120 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 124 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 125 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 126 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 128 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 129 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 142 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 147) :=
  covered_of_runs (top_valid 147) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part147
