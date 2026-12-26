import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 337 of 530 (96 runs). -/

namespace Collatz.Floor40.Part337

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 40, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28,
  60, 124, 22, 86, 54, 14, 46, 110, 30, 94, 62, 126, 3, 35, 99, 75, 43, 107, 59, 123, 15, 31, 95,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  302, 312, 0, 0, 447, 420, 310, 0, 308, 198, 201, 0, 0, 290, 313, 207, 0, 233, 212, 207, 0, 0,
  213, 214, 0, 196, 213, 347, 0, 317, 211, 200, 0, 0, 496, 518, 428, 0, 404, 407, 428, 0, 0, 307,
  301, 236, 0, 202, 317, 308, 0, 0, 310, 303, 398, 0, 429, 325, 318, 0, 0, 217, 202, 400, 0, 435,
  318, 307, 0, 0, 210, 213, 211, 212, 0, 0, 313, 303, 0, 328, 302, 209, 0, 201, 194, 212, 0, 207,
  0, 218, 0, 207, 199, 314, 0, 362, 430, 402, 0, 0, 318, 323, 206, 0, 196, 313, 303, 0, 211, 215,
  0, 201, 0, 236, 320, 328, 0, 294, 311, 0, 0, 325, 306, 446, 0, 424, 299, 0, 305, 210, 197, 0,
  214, 208, 0, 0, 321, 318, 202, 0, 213, 219, 210, 0]

theorem paths_eq : openPaths subDepth (top 337) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 337) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 44 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 48 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 52 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 54 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 93 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 337) :=
  covered_of_runs (top_valid 337) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part337
