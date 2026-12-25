import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 291 of 530 (96 runs). -/

namespace Collatz.Floor40.Part291

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 120, 4, 20, 84, 52, 12, 44, 108, 28, 92,
  60, 124, 18, 50, 114, 10, 74, 106, 26, 90, 58, 122, 107, 27, 59, 123, 7, 71, 39, 23, 87, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 400, 402, 314, 0, 307, 394, 404, 0, 0, 499, 492, 303, 0, 307, 410, 408, 0, 0, 307, 301, 198,
  0, 208, 415, 405, 0, 0, 323, 307, 197, 0, 211, 310, 368, 0, 0, 198, 213, 294, 0, 308, 0, 204,
  236, 198, 0, 219, 324, 303, 0, 0, 210, 211, 213, 0, 199, 0, 208, 209, 214, 202, 0, 0, 307, 305,
  408, 0, 417, 307, 305, 0, 0, 202, 207, 310, 0, 323, 0, 216, 210, 207, 220, 0, 0, 316, 300, 206,
  0, 210, 301, 328, 0, 205, 0, 204, 209, 198, 0, 0, 304, 315, 319, 0, 311, 419, 429, 0, 200, 214,
  0, 0, 207, 232, 213, 206, 0, 0, 308, 322, 306, 0, 309, 413, 418, 0, 0, 312, 304, 305, 311, 0, 0,
  204, 207, 230, 210, 0, 0, 304, 326, 232, 0, 204]

theorem paths_eq : openPaths subDepth (top 291) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 291) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 11 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 14 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 20 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 24 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 25 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 29 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 33 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 37 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 45 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 49 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 54 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 59 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 64 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 66 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 68 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 75 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 79 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 82 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 86 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 90 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 93 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 97 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 101 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 106 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 114 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 119 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 122 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 124 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 128 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 135 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 140 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 144 := forall_lt_chunk a41 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 291) :=
  covered_of_runs (top_valid 291) paths_eq (by decide) (by decide)
    (fun i hi => a42 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part291
