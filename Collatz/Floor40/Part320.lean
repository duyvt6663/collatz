import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 320 of 530 (96 runs). -/

namespace Collatz.Floor40.Part320

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 48, 112, 8, 40, 104, 88, 4, 68, 36, 100, 20, 84, 52, 116, 76, 44, 108, 28, 92,
  60, 124, 6, 70, 102, 14, 78, 46, 110, 30, 94, 62, 19, 83, 51, 43, 107, 27, 91, 123, 15, 79, 111,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  201, 216, 0, 0, 305, 327, 222, 200, 0, 0, 207, 204, 305, 0, 299, 314, 305, 0, 0, 434, 432, 209,
  0, 207, 0, 211, 200, 299, 0, 307, 0, 216, 207, 0, 324, 304, 202, 0, 207, 434, 429, 0, 0, 299,
  306, 299, 0, 330, 403, 461, 0, 0, 508, 494, 404, 0, 402, 0, 216, 237, 314, 0, 319, 206, 207, 0,
  0, 307, 313, 417, 0, 425, 299, 299, 0, 0, 200, 204, 213, 218, 0, 0, 304, 307, 196, 214, 0, 327,
  0, 304, 403, 434, 0, 0, 305, 294, 204, 0, 218, 300, 305, 0, 0, 206, 209, 213, 0, 203, 0, 309,
  299, 209, 0, 205, 210, 200, 0, 0, 198, 227, 310, 0, 333, 434, 407, 0, 0, 313, 341, 303, 328, 0,
  228, 220, 0, 0, 320, 305, 213, 223, 0, 208, 199, 0]

theorem paths_eq : openPaths subDepth (top 320) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 320) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 53 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 54 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 103 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 136 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 138 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 142 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 320) :=
  covered_of_runs (top_valid 320) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part320
