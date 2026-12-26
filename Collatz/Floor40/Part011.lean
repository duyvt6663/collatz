import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 11 of 530 (88 runs). -/

namespace Collatz.Floor40.Part011

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 80, 48, 8, 40, 104, 24, 88, 56, 120, 10, 74, 42, 26, 90, 58, 122, 6, 70, 38, 102, 22, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 9, 25, 89, 57, 69, 37, 101, 53, 117, 29, 93, 125]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 306, 313, 202, 0, 237, 201, 194, 0, 205, 0, 201, 0, 201, 212, 342, 0, 325, 401, 396, 0, 0,
  334, 314, 203, 0, 206, 300, 312, 0, 0, 307, 299, 223, 0, 217, 213, 214, 0, 300, 0, 317, 221, 203,
  0, 0, 418, 409, 327, 0, 315, 299, 298, 0, 0, 208, 207, 412, 0, 414, 304, 308, 0, 0, 201, 204,
  210, 238, 0, 0, 321, 320, 218, 0, 206, 303, 297, 0, 0, 297, 317, 407, 0, 423, 410, 423, 0, 0,
  321, 315, 432, 0, 417, 498, 522, 0, 196, 209, 0, 0, 317, 308, 208, 0, 213, 200, 241, 0, 289, 312,
  0, 0, 301, 304, 401, 0, 405, 296, 0, 307, 217, 213, 0, 228, 0, 218, 323, 305, 0, 195, 0, 218]

theorem paths_eq : openPaths subDepth (top 11) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 11) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 61 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 83 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 84 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 85 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 89 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 93 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 11) :=
  covered_of_runs (top_valid 11) paths_eq (by decide) (by decide)
    (fun i hi => a40 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part011
