import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 393 of 530 (96 runs). -/

namespace Collatz.Floor40.Part393

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 40, 104, 88, 4, 68, 20, 52, 116, 76, 44, 108, 1, 65, 33, 113, 9, 73, 41, 105, 25, 89, 121, 5,
  69, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 7, 71, 39, 103, 87, 55, 119, 31, 95,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  207, 0, 218, 0, 216, 234, 306, 0, 319, 0, 214, 215, 0, 312, 307, 235, 0, 219, 319, 0, 326, 0,
  415, 414, 303, 0, 315, 0, 205, 208, 329, 0, 321, 204, 209, 0, 0, 325, 312, 221, 0, 228, 200, 200,
  0, 208, 0, 203, 398, 443, 0, 0, 314, 308, 202, 0, 213, 307, 313, 0, 0, 207, 209, 352, 0, 308, 0,
  215, 209, 228, 0, 223, 302, 313, 0, 225, 0, 208, 211, 210, 0, 0, 320, 302, 320, 0, 300, 405, 439,
  0, 0, 428, 441, 495, 0, 524, 297, 295, 0, 0, 407, 422, 307, 0, 298, 206, 211, 0, 0, 416, 416,
  303, 0, 306, 0, 240, 202, 303, 0, 321, 328, 305, 0, 0, 401, 429, 198, 221, 0, 0, 324, 326, 228,
  0, 214, 0, 196, 208, 307, 0, 297, 0, 213, 207]

theorem paths_eq : openPaths subDepth (top 393) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 393) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 42 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 57 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 61 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 65 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 69 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 73 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 78 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 83 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 86 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 88 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 91 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 92 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 95 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 96 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 100 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 101 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 109 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 117 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 131 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 136 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 140 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 393) :=
  covered_of_runs (top_valid 393) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part393
