import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 304 of 530 (96 runs). -/

namespace Collatz.Floor40.Part304

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  72, 40, 104, 24, 4, 68, 84, 52, 116, 12, 44, 108, 1, 65, 97, 49, 9, 73, 41, 105, 25, 89, 57, 5,
  69, 37, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 7, 71, 39, 103, 23, 55, 119, 31, 95,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  201, 0, 214, 308, 310, 0, 0, 213, 211, 201, 0, 213, 217, 215, 0, 0, 306, 313, 326, 0, 321, 315,
  307, 0, 0, 392, 409, 201, 0, 228, 0, 196, 199, 303, 0, 306, 203, 207, 0, 0, 330, 290, 202, 212,
  0, 203, 215, 0, 332, 0, 303, 432, 415, 0, 0, 358, 313, 240, 0, 203, 296, 333, 0, 0, 208, 200,
  198, 0, 212, 0, 293, 327, 215, 0, 204, 199, 201, 0, 319, 0, 314, 195, 201, 0, 0, 406, 402, 313,
  0, 311, 506, 500, 0, 0, 408, 417, 413, 0, 434, 324, 311, 0, 0, 219, 213, 319, 0, 300, 327, 293,
  0, 0, 426, 406, 302, 293, 0, 0, 221, 214, 440, 0, 448, 315, 308, 0, 0, 203, 215, 228, 222, 0, 0,
  311, 298, 310, 324, 0, 0, 203, 214, 215, 0, 204]

theorem paths_eq : openPaths subDepth (top 304) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 304) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 64 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 68 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 75 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 80 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 85 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 86 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 91 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 94 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 95 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 98 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 124 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 129 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 304) :=
  covered_of_runs (top_valid 304) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part304
