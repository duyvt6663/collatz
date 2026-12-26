import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 456 of 530 (88 runs). -/

namespace Collatz.Floor40.Part456

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  10, 26, 90, 58, 70, 38, 102, 54, 118, 30, 94, 126, 17, 81, 49, 9, 41, 105, 25, 89, 57, 121, 11,
  75, 43, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  214, 0, 208, 302, 302, 0, 0, 227, 202, 207, 0, 219, 299, 0, 334, 304, 304, 0, 0, 400, 433, 0,
  297, 297, 201, 0, 208, 0, 214, 206, 301, 0, 308, 0, 203, 211, 301, 310, 0, 0, 202, 204, 210, 0,
  207, 0, 204, 218, 200, 228, 0, 0, 325, 301, 420, 0, 416, 320, 300, 0, 0, 218, 201, 318, 0, 330,
  292, 339, 0, 0, 209, 207, 209, 0, 217, 0, 313, 305, 221, 0, 205, 405, 421, 0, 0, 312, 314, 302,
  0, 297, 213, 198, 0, 0, 403, 408, 325, 0, 315, 207, 223, 0, 221, 0, 207, 292, 316, 0, 0, 208,
  199, 313, 0, 299, 297, 299, 0, 0, 420, 461, 411, 0, 423, 316, 301, 0, 0, 413, 403, 482, 0, 505]

theorem paths_eq : openPaths subDepth (top 456) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 456) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 48 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 53 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 56 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 58 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 63 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 66 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 70 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 74 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 77 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 81 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 82 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 86 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 94 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 98 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 102 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 106 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 111 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 114 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 118 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 119 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 120 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 122 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 124 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 128 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 129 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 131 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 456) :=
  covered_of_runs (top_valid 456) paths_eq (by decide) (by decide)
    (fun i hi => a40 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part456
