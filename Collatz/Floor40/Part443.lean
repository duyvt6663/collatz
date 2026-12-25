import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 443 of 530 (96 runs). -/

namespace Collatz.Floor40.Part443

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 52, 116, 12, 28,
  92, 60, 2, 66, 34, 98, 18, 82, 114, 26, 58, 122, 3, 67, 35, 115, 7, 71, 103, 15, 79, 47, 31, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 227, 201, 205, 201, 0, 0, 313, 305, 414, 0, 408, 306, 320, 0, 0, 211, 219, 327, 0, 297, 419,
  400, 0, 0, 298, 313, 397, 0, 421, 505, 497, 0, 0, 305, 307, 402, 0, 423, 314, 330, 0, 0, 200,
  207, 295, 0, 303, 206, 204, 0, 0, 416, 416, 294, 0, 308, 207, 210, 0, 212, 0, 251, 309, 303, 0,
  0, 206, 206, 315, 0, 303, 206, 206, 0, 0, 200, 221, 429, 438, 0, 0, 306, 330, 214, 0, 205, 323,
  316, 0, 0, 197, 202, 299, 0, 312, 0, 195, 225, 231, 203, 0, 209, 0, 211, 301, 314, 0, 0, 315,
  314, 216, 0, 225, 193, 207, 0, 207, 0, 206, 219, 0, 201, 306, 348, 0, 209, 0, 212, 0, 322, 297,
  407, 0, 408, 321, 301, 0, 303, 0, 297, 208, 194, 0]

theorem paths_eq : openPaths subDepth (top 443) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 443) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 31 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 34 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 36 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 40 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 48 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 60 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 69 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 123 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 126 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 131 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 136 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 140 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 443) :=
  covered_of_runs (top_valid 443) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part443
