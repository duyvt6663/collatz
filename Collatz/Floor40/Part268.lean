import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 268 of 530 (96 runs). -/

namespace Collatz.Floor40.Part268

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
  196, 211, 0, 204, 0, 192, 329, 305, 0, 293, 331, 0, 0, 299, 331, 413, 0, 432, 305, 0, 309, 230,
  195, 0, 220, 203, 0, 0, 310, 328, 212, 0, 229, 207, 220, 0, 0, 486, 500, 414, 0, 418, 427, 442,
  0, 0, 317, 311, 214, 0, 211, 316, 303, 0, 0, 331, 315, 427, 0, 418, 308, 303, 0, 0, 200, 195,
  419, 0, 439, 323, 314, 0, 0, 218, 218, 205, 203, 0, 0, 294, 302, 0, 196, 213, 0, 201, 207, 291,
  0, 306, 215, 211, 0, 0, 316, 306, 197, 0, 192, 200, 207, 0, 324, 0, 328, 200, 206, 0, 0, 403,
  413, 317, 0, 307, 0, 305, 312, 217, 0, 224, 217, 204, 0, 196, 0, 196, 0, 211, 201, 300, 0, 326,
  411, 432, 0, 0, 303, 316, 208, 0, 207, 302, 305, 0]

theorem paths_eq : openPaths subDepth (top 268) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 268) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 41 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 42 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 47 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 57 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 70 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 129 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 133 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 268) :=
  covered_of_runs (top_valid 268) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part268
