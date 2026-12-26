import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 241 of 530 (96 runs). -/

namespace Collatz.Floor40.Part241

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  96, 16, 48, 112, 84, 52, 116, 12, 76, 28, 60, 124, 1, 33, 97, 17, 81, 49, 113, 9, 73, 41, 121, 5,
  69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 29, 93, 61, 125, 7, 39, 103, 15, 79, 47, 111, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 227, 226, 209, 0, 202, 0, 208, 208, 315, 0, 314, 0, 207, 209, 299, 0, 327, 227, 198, 0, 0,
  317, 316, 236, 0, 220, 308, 0, 335, 0, 426, 401, 331, 0, 314, 225, 0, 215, 0, 217, 207, 313, 0,
  323, 402, 415, 0, 0, 311, 329, 225, 0, 203, 311, 329, 0, 0, 310, 301, 217, 0, 218, 200, 208, 0,
  226, 0, 208, 308, 356, 0, 0, 412, 387, 318, 0, 312, 215, 212, 0, 0, 433, 406, 540, 0, 502, 299,
  316, 0, 0, 421, 440, 204, 0, 206, 334, 318, 0, 216, 0, 215, 210, 208, 0, 0, 315, 309, 311, 0,
  312, 426, 431, 0, 203, 0, 218, 0, 211, 216, 299, 0, 322, 0, 215, 212, 307, 0, 309, 290, 312, 0,
  0, 412, 419, 209, 213, 0, 0, 313, 297, 213, 0, 207]

theorem paths_eq : openPaths subDepth (top 241) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 241) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 29 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 58 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 64 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 69 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 73 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 75 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 78 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 82 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 84 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 86 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 87 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 91 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 95 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 128 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 136 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 140 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 241) :=
  covered_of_runs (top_valid 241) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part241
