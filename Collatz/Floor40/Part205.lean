import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 205 of 530 (88 runs). -/

namespace Collatz.Floor40.Part205

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 24, 88, 56, 120, 12, 76, 44, 108, 28, 92, 124, 2, 34,
  98, 10, 74, 42, 106, 90, 58, 122, 11, 43, 107, 91, 7, 71, 23, 55, 119, 79, 47, 111]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 349, 294, 407, 0, 422, 300, 300, 0, 0, 208, 204, 430, 0, 431, 499, 501, 0, 0, 318, 306, 412,
  0, 409, 204, 208, 0, 0, 339, 315, 204, 211, 0, 0, 202, 222, 331, 0, 309, 308, 305, 0, 0, 398,
  395, 0, 407, 408, 329, 0, 307, 204, 201, 0, 0, 330, 319, 215, 0, 201, 318, 329, 0, 215, 0, 217,
  202, 202, 0, 215, 0, 201, 310, 357, 0, 211, 0, 201, 301, 334, 0, 0, 304, 305, 409, 0, 420, 0,
  223, 224, 327, 0, 295, 216, 201, 0, 201, 210, 0, 204, 0, 219, 307, 328, 0, 197, 0, 209, 301, 0,
  340, 199, 203, 0, 318, 297, 0, 427, 0, 404, 321, 300, 0, 205, 0, 209, 302, 291, 0, 0, 210, 201]

theorem paths_eq : openPaths subDepth (top 205) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 205) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 34 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 47 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 50 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 55 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 57 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 61 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 86 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 89 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 96 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 101 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 103 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 108 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 111 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 126 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 132 := forall_lt_chunk a41 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 205) :=
  covered_of_runs (top_valid 205) paths_eq (by decide) (by decide)
    (fun i hi => a42 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part205
