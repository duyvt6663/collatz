import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 355 of 530 (88 runs). -/

namespace Collatz.Floor40.Part355

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 88, 56, 120, 2, 66, 34, 98, 82, 50, 114, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 1, 65, 97, 49, 5, 69, 37, 13, 77, 109, 29, 93]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  311, 0, 343, 420, 401, 0, 0, 304, 311, 198, 0, 204, 314, 319, 0, 0, 207, 210, 217, 0, 202, 218,
  204, 0, 0, 306, 321, 216, 0, 206, 0, 200, 202, 305, 0, 340, 313, 317, 0, 0, 417, 408, 210, 217,
  0, 0, 313, 314, 212, 0, 207, 314, 0, 313, 424, 428, 0, 0, 520, 511, 400, 0, 412, 410, 409, 0, 0,
  304, 328, 209, 0, 213, 323, 306, 0, 0, 317, 316, 412, 0, 402, 307, 367, 0, 0, 200, 219, 313, 0,
  316, 226, 193, 0, 0, 214, 202, 204, 211, 0, 0, 327, 320, 212, 211, 0, 235, 212, 0, 0, 336, 323,
  224, 0, 198, 212, 207, 0, 392, 399, 0, 0, 302, 306, 305, 329, 0, 0, 202, 226, 321, 0, 317]

theorem paths_eq : openPaths subDepth (top 355) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 355) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 64 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 68 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 72 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 78 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 80 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 82 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 87 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 90 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 95 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 102 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 106 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 110 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 114 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 117 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 123 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 127 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 131 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 132 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 355) :=
  covered_of_runs (top_valid 355) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part355
