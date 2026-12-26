import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 387 of 530 (96 runs). -/

namespace Collatz.Floor40.Part387

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 88, 56, 120, 100, 20, 52, 116, 12, 76, 108, 28,
  92, 60, 124, 18, 82, 114, 74, 42, 106, 26, 90, 58, 122, 75, 27, 91, 123, 7, 39, 103, 55, 119, 31,
  95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  416, 0, 410, 502, 523, 0, 0, 295, 310, 416, 0, 406, 326, 316, 0, 0, 209, 196, 423, 0, 400, 310,
  294, 0, 0, 205, 214, 308, 0, 312, 303, 315, 0, 0, 428, 401, 204, 225, 0, 0, 315, 310, 216, 0,
  214, 217, 211, 0, 0, 206, 223, 212, 209, 0, 0, 303, 319, 216, 0, 215, 296, 328, 0, 200, 0, 204,
  201, 232, 0, 0, 308, 306, 301, 0, 319, 412, 419, 0, 214, 0, 205, 315, 308, 0, 214, 0, 208, 0,
  219, 210, 313, 0, 295, 208, 224, 0, 0, 308, 331, 411, 0, 409, 314, 309, 0, 0, 190, 206, 215, 0,
  208, 217, 0, 205, 306, 322, 0, 209, 0, 203, 325, 306, 0, 394, 0, 409, 332, 313, 0, 219, 214, 0,
  0, 292, 310, 310, 292, 0, 0, 207, 216, 222, 0, 208]

theorem paths_eq : openPaths subDepth (top 387) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 387) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 4 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 9 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 13 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 27 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 30 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 34 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 35 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 37 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 41 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 133 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 135 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 143 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 387) :=
  covered_of_runs (top_valid 387) paths_eq (by decide) (by decide)
    (fun i hi => a45 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part387
