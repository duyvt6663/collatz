import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 192 of 530 (88 runs). -/

namespace Collatz.Floor40.Part192

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 24, 88, 56, 68, 36, 100, 52, 116, 28, 92, 124, 9, 73, 41, 25, 89, 57, 121, 5, 69, 37, 101, 21,
  53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 7, 39, 103, 23, 87, 55, 119, 15, 79, 47]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  201, 216, 0, 0, 323, 297, 212, 0, 212, 205, 211, 0, 327, 306, 0, 0, 312, 317, 418, 0, 421, 306,
  0, 298, 230, 203, 0, 207, 0, 213, 333, 304, 0, 208, 0, 232, 0, 308, 308, 207, 0, 199, 207, 231,
  0, 292, 0, 317, 218, 200, 0, 0, 400, 404, 290, 0, 314, 307, 295, 0, 0, 206, 202, 391, 0, 425,
  291, 295, 0, 0, 217, 195, 210, 237, 0, 0, 309, 327, 208, 0, 201, 306, 317, 0, 0, 313, 299, 409,
  0, 430, 410, 414, 0, 0, 325, 302, 413, 0, 415, 492, 499, 0, 205, 0, 206, 0, 212, 224, 301, 0,
  329, 415, 399, 0, 0, 314, 334, 202, 0, 208, 301, 318, 0, 0, 307, 316, 215, 0, 219, 212, 201, 0]

theorem paths_eq : openPaths subDepth (top 192) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 192) paths groups i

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
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 52 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 72 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 81 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 85 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 89 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 90 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 91 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 95 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 98 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 126 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 192) :=
  covered_of_runs (top_valid 192) paths_eq (by decide) (by decide)
    (fun i hi => a41 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part192
