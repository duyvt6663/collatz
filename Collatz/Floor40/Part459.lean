import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 459 of 530 (96 runs). -/

namespace Collatz.Floor40.Part459

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  106, 26, 58, 122, 6, 70, 38, 22, 86, 94, 62, 126, 17, 49, 113, 9, 73, 105, 25, 89, 57, 121, 3,
  19, 83, 51, 11, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  223, 0, 213, 221, 206, 0, 215, 0, 213, 316, 311, 0, 0, 322, 305, 421, 0, 455, 322, 307, 0, 299,
  0, 312, 213, 207, 0, 218, 0, 195, 316, 298, 0, 0, 200, 207, 209, 218, 0, 191, 0, 210, 308, 300,
  0, 0, 216, 204, 310, 0, 300, 0, 204, 206, 196, 0, 218, 321, 298, 0, 0, 307, 305, 438, 0, 410, 0,
  202, 216, 303, 0, 308, 203, 198, 0, 0, 215, 198, 199, 203, 0, 218, 0, 203, 298, 311, 0, 0, 410,
  404, 322, 0, 313, 215, 201, 0, 0, 298, 295, 420, 0, 416, 306, 313, 0, 0, 207, 213, 304, 0, 300,
  222, 227, 0, 0, 303, 303, 205, 204, 0, 0, 305, 319, 429, 0, 420, 353, 323, 0, 0, 229, 211, 431,
  0, 400, 503, 501, 0, 0, 335, 294, 403, 0, 425]

theorem paths_eq : openPaths subDepth (top 459) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 459) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 84 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 88 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 89 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 92 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 97 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 99 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 101 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 103 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 108 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 111 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 116 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 121 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 123 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 125 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 127 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 132 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 134 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 135 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 136 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 143 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 459) :=
  covered_of_runs (top_valid 459) paths_eq (by decide) (by decide)
    (fun i hi => a45 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part459
