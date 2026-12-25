import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 335 of 530 (96 runs). -/

namespace Collatz.Floor40.Part335

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  80, 48, 112, 8, 72, 40, 24, 88, 56, 120, 66, 18, 82, 114, 74, 42, 106, 26, 90, 58, 122, 6, 70,
  38, 102, 22, 86, 54, 14, 78, 46, 110, 30, 94, 62, 126, 41, 89, 57, 121, 5, 69, 101, 21, 85, 29,
  61, 125]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 224, 208, 308, 0, 300, 264, 203, 0, 0, 317, 309, 205, 0, 206, 211, 211, 0, 314, 0, 313, 227,
  228, 0, 0, 453, 418, 306, 0, 301, 207, 0, 212, 223, 0, 193, 306, 308, 0, 213, 0, 202, 0, 225,
  215, 306, 0, 300, 203, 221, 0, 0, 303, 293, 425, 0, 419, 323, 295, 0, 0, 210, 209, 324, 0, 311,
  418, 410, 0, 0, 339, 301, 213, 0, 191, 319, 296, 0, 0, 210, 209, 222, 0, 202, 0, 402, 415, 313,
  0, 327, 211, 222, 0, 0, 308, 317, 497, 0, 497, 438, 414, 0, 0, 405, 397, 294, 0, 319, 0, 209,
  216, 0, 199, 205, 312, 0, 306, 199, 204, 0, 0, 407, 410, 299, 0, 310, 0, 303, 309, 217, 0, 203,
  321, 314, 0, 0, 204, 205, 212, 212, 0, 0, 291, 298]

theorem paths_eq : openPaths subDepth (top 335) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 335) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 25 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 52 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 86 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 89 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 94 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 96 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 98 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 99 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 100 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 103 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 121 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 136 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 143 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 335) :=
  covered_of_runs (top_valid 335) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part335
