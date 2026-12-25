import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 358 of 530 (72 runs). -/

namespace Collatz.Floor40.Part358

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 65, 33, 97, 81, 49, 113, 73, 25, 89, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109,
  29, 93, 61, 87, 55, 119, 15, 79, 47, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 210, 213, 328, 0, 296, 296, 292, 0, 0, 408, 418, 233, 201, 0, 0, 305, 325, 213, 0, 201, 0,
  202, 213, 0, 193, 220, 334, 0, 306, 0, 209, 217, 309, 0, 308, 409, 404, 0, 0, 504, 516, 411, 0,
  417, 429, 418, 0, 0, 307, 331, 219, 0, 191, 309, 313, 0, 0, 304, 304, 444, 0, 423, 317, 322, 0,
  0, 200, 226, 311, 0, 319, 216, 208, 0, 0, 218, 233, 201, 224, 0, 0, 299, 301, 197, 0, 205, 307,
  320, 0, 0, 218, 205, 202, 0, 225, 0, 333, 341, 206, 0, 200, 407, 419, 0, 0, 320, 307]

theorem paths_eq : openPaths subDepth (top 358) = paths := by decide +kernel

theorem paths_len : paths.length = 36 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 358) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 41 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 42 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 44 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 60 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 62 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 64 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 69 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 72 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 86 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 88 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 93 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 108 := forall_lt_chunk a34 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 358) :=
  covered_of_runs (top_valid 358) paths_eq (by decide) (by decide)
    (fun i hi => a35 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part358
