import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 171 of 530 (96 runs). -/

namespace Collatz.Floor40.Part171

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 80, 68, 36, 100, 12, 44, 108, 60, 124, 1, 65, 33, 97, 17, 81, 113, 105, 25, 57, 121,
  5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 93, 61, 125, 23, 87, 119, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 208, 197, 213, 199, 0, 0, 308, 315, 214, 210, 0, 200, 211, 0, 0, 307, 310, 203, 0, 205, 0,
  305, 319, 413, 405, 0, 0, 300, 303, 0, 201, 220, 320, 0, 289, 420, 0, 410, 304, 314, 0, 0, 198,
  241, 314, 0, 303, 221, 201, 0, 0, 288, 337, 205, 207, 0, 0, 208, 198, 206, 0, 211, 0, 243, 208,
  309, 0, 304, 420, 444, 0, 0, 500, 507, 307, 0, 316, 392, 404, 0, 0, 308, 301, 211, 0, 221, 405,
  400, 0, 0, 316, 301, 208, 0, 207, 311, 347, 0, 0, 323, 340, 405, 0, 406, 0, 204, 206, 306, 0,
  296, 205, 222, 0, 199, 214, 0, 0, 311, 302, 194, 207, 0, 204, 0, 208, 307, 319, 0, 0, 196, 212,
  326, 0, 305, 390, 426, 0, 0, 296, 298, 204, 0, 207]

theorem paths_eq : openPaths subDepth (top 171) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 171) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 74 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 75 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 82 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 140 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 171) :=
  covered_of_runs (top_valid 171) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part171
