import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 142 of 530 (88 runs). -/

namespace Collatz.Floor40.Part142

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 68, 36, 100, 20, 84, 52, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90,
  58, 122, 6, 70, 38, 102, 86, 54, 118, 33, 97, 17, 81, 113, 9, 73, 41, 5, 69, 101, 53]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 305, 329, 409, 0, 432, 301, 300, 0, 0, 200, 221, 296, 0, 307, 204, 207, 0, 0, 216, 228, 201,
  0, 208, 307, 301, 0, 0, 205, 223, 223, 203, 0, 0, 317, 312, 213, 0, 206, 342, 330, 0, 0, 395,
  406, 304, 0, 321, 210, 205, 0, 0, 297, 313, 401, 0, 434, 551, 530, 0, 0, 405, 412, 405, 0, 414,
  315, 325, 0, 0, 229, 207, 308, 0, 308, 213, 217, 0, 0, 311, 314, 294, 0, 299, 437, 415, 0, 211,
  0, 203, 315, 300, 0, 0, 224, 207, 205, 194, 0, 0, 311, 338, 437, 0, 439, 319, 301, 0, 291, 0,
  314, 310, 310, 0, 0, 216, 216, 200, 0, 211, 223, 0, 214, 300, 302, 0, 204, 0, 202, 203, 0, 204]

theorem paths_eq : openPaths subDepth (top 142) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 142) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 56 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 57 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 58 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 61 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 65 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 67 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 72 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 75 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 85 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 89 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 91 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 96 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 101 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 104 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 106 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 110 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 112 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 117 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 124 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 129 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 132 := forall_lt_chunk a41 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 142) :=
  covered_of_runs (top_valid 142) paths_eq (by decide) (by decide)
    (fun i hi => a42 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part142
