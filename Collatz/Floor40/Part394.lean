import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 394 of 530 (96 runs). -/

namespace Collatz.Floor40.Part394

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  18, 82, 50, 42, 106, 26, 90, 122, 14, 78, 110, 62, 5, 69, 101, 13, 77, 45, 109, 29, 93, 61, 3,
  67, 35, 99, 19, 83, 51, 115, 75, 43, 107, 27, 91, 59, 123, 7, 39, 103, 87, 15, 79, 47, 111, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 317, 300, 206, 0, 212, 212, 206, 0, 0, 213, 207, 307, 0, 298, 419, 405, 0, 0, 310, 314, 315,
  320, 0, 231, 204, 0, 0, 316, 298, 203, 196, 0, 199, 217, 0, 215, 196, 0, 0, 323, 322, 209, 197,
  0, 328, 0, 296, 444, 397, 0, 0, 325, 299, 205, 0, 203, 305, 313, 0, 0, 203, 207, 194, 0, 198, 0,
  295, 318, 213, 0, 227, 406, 418, 0, 0, 298, 301, 322, 0, 321, 419, 417, 0, 0, 485, 489, 408, 0,
  415, 0, 212, 214, 315, 0, 300, 199, 202, 0, 0, 302, 310, 407, 0, 409, 297, 309, 0, 0, 212, 209,
  198, 0, 214, 0, 222, 207, 300, 0, 320, 0, 214, 206, 0, 195, 209, 299, 0, 313, 310, 309, 0, 0,
  409, 430, 219, 201, 0, 0, 304, 302, 211, 0, 217]

theorem paths_eq : openPaths subDepth (top 394) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 394) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 72 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 77 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 80 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 82 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 85 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 86 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 140 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 394) :=
  covered_of_runs (top_valid 394) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part394
