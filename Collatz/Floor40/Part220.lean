import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 220 of 530 (96 runs). -/

namespace Collatz.Floor40.Part220

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 72, 40, 120, 36, 100, 20, 84, 52, 12, 76, 108, 65, 33, 97, 17, 9, 73, 41, 105, 25, 57, 121, 5,
  37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 7, 71, 39, 103, 23, 87, 119, 31, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 303, 311, 209, 0, 206, 209, 208, 0, 210, 0, 207, 315, 0, 311, 203, 204, 0, 0, 305, 313, 395,
  0, 434, 297, 308, 0, 208, 0, 207, 307, 313, 0, 212, 0, 204, 0, 223, 203, 306, 0, 323, 204, 196,
  0, 0, 210, 207, 362, 0, 307, 202, 204, 0, 0, 428, 402, 291, 0, 301, 198, 203, 0, 198, 0, 199,
  319, 308, 0, 0, 210, 213, 214, 200, 0, 0, 303, 297, 394, 0, 413, 296, 311, 0, 0, 205, 234, 321,
  0, 295, 422, 407, 0, 0, 312, 297, 417, 0, 407, 507, 499, 0, 0, 309, 317, 441, 0, 425, 315, 306,
  0, 0, 208, 203, 402, 412, 0, 0, 310, 302, 199, 0, 211, 290, 293, 0, 0, 210, 202, 322, 0, 306, 0,
  207, 213, 224, 206, 0, 208, 0, 220, 325, 313, 0]

theorem paths_eq : openPaths subDepth (top 220) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 220) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 55 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 72 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 77 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 80 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 82 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 87 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 90 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 95 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 98 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 99 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 100 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 103 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 105 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 114 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 123 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 128 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 131 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 135 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 140 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 142 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 220) :=
  covered_of_runs (top_valid 220) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part220
