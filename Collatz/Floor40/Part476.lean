import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 476 of 530 (96 runs). -/

namespace Collatz.Floor40.Part476

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  40, 88, 56, 120, 4, 68, 100, 20, 84, 28, 60, 124, 65, 17, 81, 113, 73, 41, 105, 25, 89, 57, 121,
  5, 69, 37, 101, 21, 85, 53, 13, 77, 45, 109, 29, 93, 61, 125, 7, 71, 39, 23, 87, 55, 119, 79, 47,
  111]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  216, 210, 0, 206, 229, 0, 0, 316, 304, 205, 0, 201, 421, 413, 0, 0, 301, 310, 321, 304, 0, 0,
  203, 229, 292, 0, 293, 204, 207, 0, 203, 0, 205, 341, 321, 0, 0, 207, 210, 0, 216, 202, 298, 0,
  311, 0, 204, 210, 213, 207, 0, 0, 301, 327, 207, 0, 203, 313, 308, 0, 0, 435, 397, 302, 0, 295,
  203, 214, 0, 0, 304, 300, 415, 0, 415, 301, 306, 0, 0, 214, 205, 311, 0, 309, 196, 211, 0, 0,
  211, 211, 419, 412, 0, 0, 314, 301, 240, 0, 205, 325, 325, 0, 0, 501, 540, 423, 0, 431, 411, 418,
  0, 0, 316, 312, 302, 311, 0, 0, 207, 213, 208, 0, 228, 0, 309, 317, 202, 0, 221, 410, 454, 0, 0,
  299, 310, 202, 205, 0, 0, 331, 313, 209, 0, 213]

theorem paths_eq : openPaths subDepth (top 476) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 476) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 57 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 61 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 70 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 72 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 74 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 76 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 84 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 89 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 91 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 95 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 99 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 103 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 104 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 105 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 129 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 476) :=
  covered_of_runs (top_valid 476) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part476
