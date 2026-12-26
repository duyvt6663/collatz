import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 477 of 530 (88 runs). -/

namespace Collatz.Floor40.Part477

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  66, 18, 82, 114, 22, 86, 54, 46, 110, 30, 94, 126, 65, 33, 97, 17, 81, 49, 113, 9, 73, 105, 3,
  67, 99, 19, 83, 51, 115, 7, 71, 39, 103, 23, 87, 55, 119, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 207, 199, 0, 209, 200, 306, 0, 317, 0, 201, 195, 299, 0, 314, 220, 213, 0, 0, 213, 211, 227,
  0, 210, 301, 302, 0, 0, 395, 423, 323, 0, 295, 0, 295, 309, 218, 200, 0, 0, 306, 304, 197, 0,
  211, 300, 309, 0, 0, 419, 431, 324, 0, 296, 207, 199, 0, 0, 197, 210, 298, 0, 301, 0, 217, 202,
  0, 221, 216, 341, 0, 298, 0, 203, 200, 219, 0, 210, 306, 306, 0, 0, 314, 296, 420, 0, 417, 321,
  0, 312, 207, 209, 0, 0, 437, 413, 314, 0, 303, 292, 297, 0, 0, 404, 422, 502, 0, 549, 424, 402,
  0, 213, 0, 205, 314, 313, 0, 0, 204, 229, 339, 0, 338, 415, 421, 0, 0, 295, 320, 221, 0, 204]

theorem paths_eq : openPaths subDepth (top 477) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 477) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 75 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 79 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 83 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 86 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 94 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 98 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 100 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 104 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 105 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 107 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 108 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 123 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 477) :=
  covered_of_runs (top_valid 477) paths_eq (by decide) (by decide)
    (fun i hi => a40 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part477
