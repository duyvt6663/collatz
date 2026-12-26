import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 348 of 530 (88 runs). -/

namespace Collatz.Floor40.Part348

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 72, 40, 104, 24, 88, 56, 4, 68, 36, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92, 60, 124, 6, 70,
  38, 102, 22, 54, 118, 30, 94, 62, 3, 67, 83, 51, 115, 11, 43, 107, 71, 39, 103, 23]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 315, 319, 430, 0, 410, 303, 293, 0, 0, 199, 203, 296, 0, 311, 203, 217, 0, 0, 239, 230, 312,
  309, 0, 0, 205, 208, 225, 0, 213, 0, 305, 311, 204, 0, 193, 442, 395, 0, 0, 301, 314, 507, 0,
  535, 419, 407, 0, 0, 411, 410, 328, 0, 333, 209, 237, 0, 0, 309, 346, 314, 0, 304, 421, 395, 0,
  298, 0, 293, 210, 214, 0, 0, 409, 418, 318, 0, 307, 221, 236, 0, 214, 0, 212, 313, 321, 0, 303,
  0, 334, 221, 206, 0, 0, 221, 215, 216, 0, 207, 302, 306, 0, 0, 312, 328, 327, 0, 303, 406, 398,
  0, 0, 216, 219, 209, 198, 0, 0, 295, 325, 0, 220, 198, 310, 0, 308, 211, 216, 0, 0, 205, 221]

theorem paths_eq : openPaths subDepth (top 348) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 348) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 42 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 44 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 45 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 46 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 49 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 60 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 64 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 68 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 74 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 77 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 81 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 85 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 89 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 104 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 109 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 113 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 125 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 132 := forall_lt_chunk a41 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 348) :=
  covered_of_runs (top_valid 348) paths_eq (by decide) (by decide)
    (fun i hi => a42 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part348
