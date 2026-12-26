import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 80 of 530 (96 runs). -/

namespace Collatz.Floor40.Part080

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 40, 104, 24, 88, 56, 120, 68, 36, 100, 20, 12, 76, 44, 108,
  28, 60, 124, 2, 66, 34, 10, 74, 42, 106, 26, 90, 122, 11, 75, 43, 123, 39, 103, 23, 87, 55, 15,
  79, 111]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 211, 206, 307, 0, 308, 326, 309, 0, 0, 423, 421, 397, 0, 420, 320, 302, 0, 0, 413, 400, 509,
  0, 539, 201, 210, 0, 207, 0, 206, 302, 310, 0, 0, 409, 411, 331, 0, 310, 225, 207, 0, 0, 331,
  319, 240, 207, 0, 0, 329, 331, 204, 0, 223, 208, 215, 0, 0, 308, 304, 226, 0, 210, 416, 401, 0,
  0, 308, 310, 202, 0, 202, 0, 199, 214, 309, 0, 307, 313, 297, 0, 0, 202, 215, 204, 0, 215, 408,
  0, 414, 307, 305, 0, 0, 216, 209, 316, 0, 317, 208, 201, 0, 0, 310, 345, 211, 201, 0, 318, 311,
  0, 0, 225, 223, 206, 0, 209, 0, 208, 220, 0, 311, 305, 208, 0, 208, 348, 348, 0, 0, 418, 415,
  303, 0, 308, 0, 206, 221, 298, 0, 318, 0, 229, 213]

theorem paths_eq : openPaths subDepth (top 80) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 80) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 20 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 21 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 23 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 25 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 30 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 34 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 35 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 54 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 63 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 64 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 77 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 121 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 123 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 127 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 131 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 138 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 142 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 80) :=
  covered_of_runs (top_valid 80) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part080
