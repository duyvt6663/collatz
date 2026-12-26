import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 158 of 530 (96 runs). -/

namespace Collatz.Floor40.Part158

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  74, 26, 90, 122, 6, 38, 102, 54, 118, 30, 94, 62, 17, 81, 113, 73, 41, 105, 25, 89, 57, 121, 99,
  19, 51, 115, 11, 75, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  211, 0, 215, 224, 0, 198, 299, 307, 0, 200, 0, 205, 310, 299, 0, 396, 0, 412, 309, 311, 0, 215,
  221, 0, 0, 302, 305, 314, 301, 0, 0, 231, 219, 228, 0, 207, 214, 0, 212, 314, 310, 0, 204, 0,
  224, 0, 209, 198, 319, 0, 312, 217, 208, 0, 0, 304, 348, 408, 0, 394, 301, 302, 0, 0, 216, 195,
  205, 219, 0, 0, 221, 200, 220, 222, 0, 0, 329, 336, 213, 0, 203, 321, 303, 0, 208, 0, 214, 199,
  196, 0, 0, 327, 299, 318, 0, 304, 409, 409, 0, 0, 226, 212, 300, 0, 296, 300, 303, 0, 0, 424,
  411, 206, 201, 0, 0, 313, 313, 208, 0, 225, 315, 308, 0, 0, 197, 219, 434, 0, 425, 313, 360, 0,
  0, 308, 296, 404, 0, 419, 520, 505, 0, 0, 412, 393]

theorem paths_eq : openPaths subDepth (top 158) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 158) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 61 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 82 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 92 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 97 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 101 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 104 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 106 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 110 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 112 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 116 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 120 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 124 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 126 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 128 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 130 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 134 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 137 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 138 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 142 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 143 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 158) :=
  covered_of_runs (top_valid 158) paths_eq (by decide) (by decide)
    (fun i hi => a45 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part158
