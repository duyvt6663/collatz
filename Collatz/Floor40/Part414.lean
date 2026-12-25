import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 414 of 530 (96 runs). -/

namespace Collatz.Floor40.Part414

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 16, 80, 112, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 12, 76, 44, 108, 28,
  92, 60, 124, 6, 70, 38, 22, 86, 54, 118, 78, 46, 110, 3, 67, 99, 19, 83, 27, 59, 123, 39, 87, 55,
  119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  196, 0, 207, 208, 0, 206, 310, 298, 0, 200, 0, 215, 0, 212, 216, 310, 0, 311, 218, 210, 0, 0,
  328, 304, 417, 0, 407, 319, 292, 0, 0, 210, 210, 331, 0, 311, 403, 441, 0, 0, 301, 322, 219, 0,
  199, 305, 314, 0, 0, 203, 207, 207, 0, 206, 0, 434, 425, 310, 0, 312, 224, 198, 0, 0, 316, 306,
  507, 0, 509, 428, 402, 0, 0, 419, 424, 311, 0, 301, 0, 311, 332, 204, 0, 204, 238, 198, 0, 307,
  0, 306, 203, 214, 0, 0, 406, 416, 306, 0, 301, 0, 205, 194, 291, 0, 307, 216, 212, 0, 0, 439,
  406, 321, 0, 302, 0, 330, 296, 219, 0, 200, 310, 292, 0, 0, 220, 215, 198, 218, 0, 0, 308, 331,
  0, 210, 205, 0, 215, 199, 301, 0, 311, 226, 216, 0]

theorem paths_eq : openPaths subDepth (top 414) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 414) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 113 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 120 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 124 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 140 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 414) :=
  covered_of_runs (top_valid 414) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part414
