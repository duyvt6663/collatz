import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 316 of 530 (96 runs). -/

namespace Collatz.Floor40.Part316

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 72, 40, 104, 56, 120, 12, 28, 92, 60, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105,
  25, 57, 121, 37, 85, 53, 117, 13, 77, 45, 29, 93, 61, 125, 19, 83, 51, 11, 43, 107, 27, 91, 59,
  123]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 214, 201, 199, 268, 0, 0, 332, 300, 0, 316, 321, 311, 0, 314, 421, 405, 0, 296, 318, 0, 0,
  199, 214, 0, 211, 200, 300, 0, 304, 218, 219, 0, 0, 191, 213, 525, 0, 497, 428, 410, 0, 0, 393,
  390, 308, 0, 300, 207, 227, 0, 0, 309, 326, 317, 0, 296, 429, 410, 0, 0, 296, 298, 220, 0, 222,
  405, 413, 0, 0, 323, 301, 200, 0, 198, 0, 213, 206, 320, 0, 307, 216, 0, 201, 211, 0, 195, 307,
  307, 0, 0, 211, 203, 304, 0, 315, 219, 201, 0, 0, 207, 205, 311, 307, 0, 0, 244, 223, 400, 0,
  404, 299, 315, 0, 308, 0, 330, 210, 220, 0, 0, 201, 204, 218, 206, 0, 203, 0, 209, 302, 316, 0,
  0, 432, 416, 320, 0, 315, 199, 218, 0, 0, 303, 320]

theorem paths_eq : openPaths subDepth (top 316) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 316) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 40 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 43 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 45 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 48 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 53 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 58 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 88 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 93 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 101 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 103 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 108 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 121 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 129 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 133 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 137 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 142 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 316) :=
  covered_of_runs (top_valid 316) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part316
