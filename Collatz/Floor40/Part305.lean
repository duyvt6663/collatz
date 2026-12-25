import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 305 of 530 (96 runs). -/

namespace Collatz.Floor40.Part305

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  18, 82, 114, 42, 106, 26, 90, 58, 14, 78, 46, 126, 5, 69, 37, 13, 77, 45, 109, 29, 93, 125, 3,
  67, 35, 99, 19, 83, 51, 115, 11, 43, 107, 27, 91, 59, 123, 71, 39, 103, 23, 15, 79, 47, 111, 31,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  211, 207, 0, 0, 318, 306, 204, 211, 0, 327, 303, 0, 0, 211, 197, 292, 0, 298, 417, 444, 0, 0,
  314, 293, 326, 0, 305, 200, 202, 0, 0, 218, 224, 210, 203, 0, 313, 0, 317, 213, 204, 0, 0, 208,
  211, 0, 461, 400, 297, 0, 306, 206, 191, 0, 0, 331, 311, 209, 0, 202, 329, 331, 0, 198, 0, 217,
  208, 204, 0, 0, 305, 299, 307, 0, 317, 413, 419, 0, 0, 409, 423, 327, 0, 312, 440, 400, 0, 0,
  532, 516, 208, 0, 202, 0, 205, 215, 311, 0, 309, 444, 424, 0, 0, 299, 344, 210, 0, 204, 309, 315,
  0, 207, 0, 211, 317, 298, 0, 0, 201, 213, 223, 0, 199, 297, 310, 0, 0, 202, 200, 396, 0, 402,
  303, 316, 0, 0, 207, 219, 201, 220, 0, 0, 311, 315]

theorem paths_eq : openPaths subDepth (top 305) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 305) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 74 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 80 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 83 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 85 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 88 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 89 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 129 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 132 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 136 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 139 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 143 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 305) :=
  covered_of_runs (top_valid 305) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part305
