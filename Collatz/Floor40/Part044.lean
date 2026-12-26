import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 44 of 530 (96 runs). -/

namespace Collatz.Floor40.Part044

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 80, 48, 112, 24, 88, 120, 2, 66, 34, 98, 18, 82, 114, 106, 26, 58, 122, 6, 70, 38,
  102, 22, 86, 54, 118, 14, 78, 46, 110, 94, 62, 126, 1, 33, 97, 81, 69, 37, 101, 13, 45, 109, 61,
  125]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  209, 210, 0, 0, 291, 318, 308, 0, 312, 420, 400, 0, 218, 0, 203, 309, 325, 0, 0, 207, 213, 224,
  214, 0, 0, 318, 306, 216, 197, 0, 423, 0, 407, 305, 314, 0, 0, 211, 209, 306, 0, 311, 216, 198,
  0, 0, 306, 322, 200, 215, 0, 0, 196, 217, 216, 0, 201, 0, 201, 225, 311, 0, 299, 416, 433, 0, 0,
  515, 518, 299, 0, 308, 405, 412, 0, 0, 318, 311, 198, 0, 217, 415, 413, 0, 0, 327, 307, 231, 0,
  199, 321, 315, 0, 0, 340, 316, 403, 0, 403, 0, 215, 209, 314, 0, 314, 222, 216, 0, 0, 214, 199,
  205, 226, 0, 0, 317, 330, 216, 200, 0, 198, 211, 0, 0, 305, 306, 217, 0, 206, 0, 313, 310, 426,
  427, 0, 0, 313, 298, 0, 218, 215, 295, 0, 295]

theorem paths_eq : openPaths subDepth (top 44) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 44) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 68 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 72 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 77 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 81 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 82 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 132 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 133 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 141 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 44) :=
  covered_of_runs (top_valid 44) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part044
