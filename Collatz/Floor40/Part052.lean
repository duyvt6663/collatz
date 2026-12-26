import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 52 of 530 (96 runs). -/

namespace Collatz.Floor40.Part052

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 88, 56, 120, 2, 66, 34, 98, 82, 50, 114, 74, 26, 90, 122, 6, 70, 38,
  102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 1, 65, 97, 49, 5, 69, 37, 13, 77, 109, 29, 93]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  320, 302, 0, 0, 428, 401, 305, 0, 302, 210, 217, 0, 0, 303, 336, 197, 0, 218, 218, 198, 0, 0,
  203, 213, 295, 0, 316, 192, 201, 0, 220, 0, 235, 320, 308, 0, 0, 304, 310, 425, 0, 418, 0, 208,
  215, 317, 0, 320, 203, 207, 0, 235, 0, 203, 210, 0, 218, 342, 308, 0, 210, 0, 213, 312, 306, 0,
  0, 431, 405, 515, 0, 494, 434, 452, 0, 0, 434, 405, 303, 0, 312, 228, 202, 0, 0, 329, 329, 304,
  0, 317, 415, 419, 0, 0, 309, 309, 207, 0, 218, 295, 303, 0, 0, 211, 216, 213, 0, 200, 0, 201,
  197, 298, 0, 316, 0, 205, 217, 0, 211, 201, 312, 0, 313, 204, 214, 0, 0, 204, 201, 0, 405, 427,
  311, 0, 305, 0, 294, 310, 199, 0, 242, 307, 313, 0]

theorem paths_eq : openPaths subDepth (top 52) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 52) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 58 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 72 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 87 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 91 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 95 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 99 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 103 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 111 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 131 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 134 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 137 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 141 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 144 := forall_lt_chunk a45 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 52) :=
  covered_of_runs (top_valid 52) paths_eq (by decide) (by decide)
    (fun i hi => a46 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part052
