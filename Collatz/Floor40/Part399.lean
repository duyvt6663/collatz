import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 399 of 530 (96 runs). -/

namespace Collatz.Floor40.Part399

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  2, 66, 98, 10, 74, 42, 26, 90, 110, 30, 62, 126, 21, 53, 117, 13, 77, 109, 29, 93, 61, 125, 3,
  67, 35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 123, 7, 23, 87, 55, 15, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  208, 200, 0, 0, 290, 314, 222, 190, 0, 321, 0, 304, 423, 431, 0, 0, 295, 292, 311, 327, 0, 0,
  205, 205, 222, 205, 0, 0, 201, 198, 214, 217, 0, 0, 310, 305, 0, 211, 204, 212, 207, 0, 0, 310,
  325, 216, 0, 203, 326, 295, 0, 223, 0, 204, 206, 203, 0, 0, 301, 304, 321, 0, 300, 403, 454, 0,
  0, 408, 406, 315, 0, 292, 425, 416, 0, 0, 491, 515, 303, 0, 296, 426, 412, 0, 0, 302, 314, 204,
  0, 204, 408, 410, 0, 0, 313, 311, 203, 0, 230, 319, 292, 0, 0, 199, 224, 335, 0, 310, 0, 210,
  205, 214, 0, 208, 292, 317, 0, 0, 206, 213, 200, 0, 217, 0, 227, 202, 211, 201, 0, 0, 330, 300,
  411, 0, 413, 301, 299, 0, 0, 216, 218, 309, 0, 306]

theorem paths_eq : openPaths subDepth (top 399) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 399) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 71 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 73 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 76 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 77 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 86 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 90 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 91 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 95 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 399) :=
  covered_of_runs (top_valid 399) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part399
