import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 469 of 530 (88 runs). -/

namespace Collatz.Floor40.Part469

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 36, 100, 12, 76, 44, 108, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 106, 26, 90,
  58, 122, 14, 78, 46, 110, 30, 94, 126, 81, 49, 113, 9, 73, 25, 57, 121, 13, 45, 109, 93]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 204, 203, 240, 194, 0, 0, 366, 295, 214, 203, 0, 0, 306, 317, 303, 0, 311, 412, 412, 0, 211,
  0, 203, 303, 310, 0, 0, 203, 200, 301, 0, 300, 425, 402, 0, 0, 312, 309, 196, 0, 209, 407, 415,
  0, 0, 526, 509, 313, 0, 299, 406, 417, 0, 0, 204, 209, 296, 0, 292, 0, 208, 206, 214, 0, 202,
  309, 301, 0, 0, 307, 316, 406, 0, 415, 414, 0, 394, 308, 301, 0, 0, 215, 200, 318, 0, 302, 231,
  206, 0, 0, 298, 331, 216, 210, 0, 202, 207, 0, 0, 317, 307, 216, 0, 223, 308, 297, 0, 0, 202,
  216, 0, 315, 298, 416, 421, 0, 0, 307, 321, 0, 223, 209, 218, 203, 0, 0, 305, 298, 213, 209, 0]

theorem paths_eq : openPaths subDepth (top 469) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 469) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 42 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 43 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 46 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 47 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 48 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 75 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 77 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 79 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 84 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 87 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 96 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 101 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 105 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 113 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 123 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 469) :=
  covered_of_runs (top_valid 469) paths_eq (by decide) (by decide)
    (fun i hi => a41 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part469
