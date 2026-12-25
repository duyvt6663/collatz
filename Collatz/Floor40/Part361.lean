import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 361 of 530 (88 runs). -/

namespace Collatz.Floor40.Part361

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  10, 26, 90, 58, 70, 38, 102, 54, 118, 30, 94, 126, 17, 81, 49, 9, 41, 105, 25, 89, 57, 121, 11,
  75, 43, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  208, 212, 0, 0, 302, 315, 216, 0, 204, 231, 211, 0, 310, 297, 0, 0, 313, 330, 416, 0, 410, 349,
  0, 327, 209, 197, 0, 207, 0, 209, 313, 308, 0, 215, 0, 207, 0, 312, 306, 229, 0, 205, 206, 230,
  0, 203, 0, 211, 0, 203, 206, 304, 0, 308, 410, 408, 0, 0, 308, 300, 222, 0, 200, 302, 320, 0, 0,
  325, 294, 204, 0, 194, 236, 208, 0, 365, 0, 313, 207, 204, 0, 0, 409, 405, 314, 0, 286, 334, 333,
  0, 0, 209, 211, 399, 0, 413, 304, 312, 0, 0, 217, 209, 202, 221, 0, 0, 333, 321, 220, 0, 220,
  328, 316, 0, 0, 314, 296, 421, 0, 412, 399, 414, 0, 0, 307, 317, 412, 0, 409, 501, 496, 0]

theorem paths_eq : openPaths subDepth (top 361) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 361) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 37 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 49 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 53 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 55 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 59 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 63 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 67 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 69 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 73 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 77 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 82 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 83 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 86 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 88 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 93 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 97 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 102 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 107 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 111 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 115 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 117 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 119 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 120 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 121 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 125 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 128 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 129 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 361) :=
  covered_of_runs (top_valid 361) paths_eq (by decide) (by decide)
    (fun i hi => a40 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part361
