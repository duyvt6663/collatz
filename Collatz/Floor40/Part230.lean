import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 230 of 530 (88 runs). -/

namespace Collatz.Floor40.Part230

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 88, 56, 120, 2, 66, 34, 98, 82, 50, 114, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 1, 65, 97, 49, 5, 69, 37, 13, 77, 109, 29, 93]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 304, 320, 399, 0, 401, 312, 305, 0, 0, 215, 231, 307, 0, 305, 207, 204, 0, 0, 212, 218, 200,
  0, 209, 305, 293, 0, 0, 206, 206, 214, 212, 0, 0, 338, 301, 306, 0, 316, 395, 423, 0, 205, 0,
  208, 302, 309, 0, 0, 202, 220, 0, 306, 308, 449, 0, 422, 492, 501, 0, 0, 395, 407, 412, 0, 421,
  322, 306, 0, 0, 196, 194, 320, 0, 316, 299, 310, 0, 0, 415, 415, 315, 0, 304, 209, 201, 0, 0,
  307, 303, 203, 0, 211, 207, 213, 0, 211, 0, 210, 319, 307, 0, 217, 0, 217, 238, 0, 215, 292, 310,
  0, 0, 241, 217, 212, 0, 221, 398, 0, 411, 320, 301, 0, 332, 0, 304, 208, 206, 0, 0, 321, 308]

theorem paths_eq : openPaths subDepth (top 230) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 230) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 57 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 61 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 88 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 125 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 132 := forall_lt_chunk a41 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 230) :=
  covered_of_runs (top_valid 230) paths_eq (by decide) (by decide)
    (fun i hi => a42 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part230
