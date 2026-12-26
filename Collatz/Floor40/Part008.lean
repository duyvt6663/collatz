import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 8 of 530 (96 runs). -/

namespace Collatz.Floor40.Part008

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  34, 82, 50, 114, 22, 54, 118, 14, 78, 94, 62, 126, 1, 65, 33, 17, 81, 49, 113, 73, 41, 105, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 107, 59, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 205, 219, 0, 213, 200, 305, 0, 318, 208, 210, 0, 0, 220, 206, 217, 215, 0, 0, 326, 312, 210,
  0, 222, 301, 300, 0, 0, 317, 323, 303, 0, 300, 409, 401, 0, 0, 318, 326, 201, 0, 212, 216, 211,
  0, 303, 0, 308, 202, 223, 0, 0, 407, 443, 310, 0, 310, 0, 214, 209, 288, 0, 311, 217, 208, 0, 0,
  199, 206, 307, 0, 317, 211, 206, 0, 0, 311, 298, 448, 0, 409, 298, 317, 0, 0, 232, 211, 195, 0,
  204, 297, 320, 0, 200, 0, 200, 204, 0, 201, 0, 402, 411, 317, 0, 305, 210, 211, 0, 0, 307, 313,
  520, 0, 547, 391, 410, 0, 0, 425, 424, 318, 0, 298, 322, 312, 0, 0, 207, 196, 197, 0, 209, 0,
  308, 318, 208, 0, 201, 411, 405, 0, 0, 312, 312]

theorem paths_eq : openPaths subDepth (top 8) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 8) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 76 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 80 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 82 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 87 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 91 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 96 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 100 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 101 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 104 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 109 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 111 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 113 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 114 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 115 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 118 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 124 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 129 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 134 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 138 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 143 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 8) :=
  covered_of_runs (top_valid 8) paths_eq (by decide) (by decide)
    (fun i hi => a45 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part008
