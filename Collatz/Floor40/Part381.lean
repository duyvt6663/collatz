import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 381 of 530 (72 runs). -/

namespace Collatz.Floor40.Part381

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 120, 4, 20, 84, 52, 12, 44, 108, 28, 92,
  60, 124, 18, 50, 114, 10, 74, 106, 26, 90, 58, 122]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  406, 0, 439, 310, 302, 0, 0, 395, 407, 507, 0, 544, 300, 324, 0, 0, 432, 420, 310, 0, 302, 189,
  212, 0, 0, 405, 418, 349, 0, 334, 213, 218, 0, 0, 299, 312, 221, 0, 212, 317, 300, 0, 210, 0,
  238, 202, 210, 0, 0, 303, 309, 206, 0, 197, 204, 210, 0, 202, 0, 198, 0, 208, 211, 319, 0, 289,
  406, 419, 0, 0, 343, 311, 209, 0, 205, 326, 310, 0, 211, 0, 212, 0, 213, 234, 299, 0, 307, 206,
  224, 0, 0, 306, 316, 207, 211, 0, 0, 197, 207, 302, 0, 299, 300, 311, 0, 0, 423, 408]

theorem paths_eq : openPaths subDepth (top 381) = paths := by decide +kernel

theorem paths_len : paths.length = 36 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 381) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 9 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 11 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 12 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 17 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 25 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 34 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 36 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 54 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 63 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 91 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 93 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 98 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 101 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 103 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 381) :=
  covered_of_runs (top_valid 381) paths_eq (by decide) (by decide)
    (fun i hi => a34 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part381
