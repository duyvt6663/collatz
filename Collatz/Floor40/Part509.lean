import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 509 of 530 (88 runs). -/

namespace Collatz.Floor40.Part509

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 120, 12, 44, 108, 28, 92, 60, 124, 18,
  50, 114, 10, 74, 106, 26, 90, 58, 122, 107, 27, 59, 123, 7, 71, 39, 23, 87, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 424, 409, 308, 0, 304, 410, 421, 0, 0, 500, 513, 326, 0, 316, 411, 401, 0, 0, 309, 300, 210,
  0, 215, 424, 404, 0, 0, 313, 318, 206, 0, 222, 303, 304, 0, 0, 207, 195, 314, 0, 313, 0, 211,
  211, 0, 198, 205, 216, 215, 0, 0, 320, 322, 426, 0, 420, 300, 306, 0, 0, 220, 204, 315, 0, 290,
  0, 212, 208, 217, 209, 0, 0, 309, 324, 215, 0, 203, 305, 305, 0, 226, 0, 213, 205, 220, 0, 0,
  307, 303, 311, 0, 331, 411, 403, 0, 212, 200, 0, 0, 210, 226, 228, 212, 0, 0, 327, 320, 309, 0,
  314, 397, 414, 0, 0, 319, 313, 309, 295, 0, 0, 218, 221, 213, 240, 0, 0, 323, 319, 209, 0, 216]

theorem paths_eq : openPaths subDepth (top 509) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 509) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 11 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 12 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 15 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 16 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 37 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 46 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 49 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 53 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 509) :=
  covered_of_runs (top_valid 509) paths_eq (by decide) (by decide)
    (fun i hi => a40 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part509
