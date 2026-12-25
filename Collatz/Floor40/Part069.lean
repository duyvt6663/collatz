import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 69 of 530 (96 runs). -/

namespace Collatz.Floor40.Part069

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 96, 16, 80, 48, 8, 72, 104, 4, 68, 36, 116, 1, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25,
  89, 57, 121, 5, 69, 37, 101, 21, 53, 117, 13, 29, 93, 61, 3, 67, 35, 99, 19, 83, 115, 27, 59, 123]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  315, 0, 307, 222, 206, 0, 0, 317, 324, 400, 0, 454, 314, 322, 0, 216, 0, 204, 310, 325, 0, 200,
  0, 207, 0, 299, 301, 204, 0, 196, 206, 219, 0, 206, 0, 202, 0, 211, 214, 232, 203, 0, 0, 320,
  300, 419, 0, 431, 318, 304, 0, 0, 204, 205, 305, 0, 317, 415, 394, 0, 0, 314, 302, 417, 0, 405,
  510, 513, 0, 0, 309, 295, 440, 0, 426, 300, 295, 0, 0, 203, 210, 312, 0, 312, 213, 193, 0, 0,
  415, 402, 308, 0, 332, 208, 206, 0, 217, 0, 210, 316, 294, 0, 0, 207, 214, 310, 0, 309, 201, 211,
  0, 0, 207, 223, 419, 411, 0, 0, 320, 313, 204, 0, 217, 312, 303, 0, 0, 203, 212, 307, 0, 325, 0,
  221, 209, 216, 216, 0, 211, 0, 199, 312, 316, 0]

theorem paths_eq : openPaths subDepth (top 69) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 69) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 57 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 72 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 81 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 88 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 123 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 127 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 131 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 135 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 140 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 142 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 69) :=
  covered_of_runs (top_valid 69) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part069
