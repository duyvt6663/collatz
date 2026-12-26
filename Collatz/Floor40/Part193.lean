import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 193 of 530 (96 runs). -/

namespace Collatz.Floor40.Part193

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
  0, 211, 205, 0, 222, 205, 317, 0, 332, 211, 219, 0, 0, 203, 206, 222, 207, 0, 0, 304, 305, 216,
  0, 230, 291, 314, 0, 0, 329, 338, 315, 0, 306, 418, 437, 0, 0, 322, 312, 213, 0, 215, 204, 220,
  0, 322, 0, 300, 201, 211, 0, 0, 385, 415, 304, 0, 322, 0, 206, 200, 286, 0, 318, 207, 208, 0, 0,
  217, 211, 302, 0, 315, 201, 202, 0, 0, 321, 304, 402, 0, 411, 306, 343, 0, 0, 209, 207, 197, 0,
  208, 312, 317, 0, 206, 0, 199, 207, 0, 205, 0, 434, 420, 290, 0, 320, 212, 227, 0, 0, 298, 289,
  489, 0, 524, 455, 400, 0, 0, 410, 411, 307, 0, 299, 306, 308, 0, 0, 202, 227, 197, 0, 217, 0,
  300, 302, 228, 0, 228, 414, 419, 0, 0, 298, 328]

theorem paths_eq : openPaths subDepth (top 193) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 193) paths groups i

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
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 76 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 78 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 82 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 96 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 100 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 101 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 104 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 109 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 111 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 113 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 114 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 115 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 118 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 129 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 138 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 139 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 143 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 144 := forall_lt_chunk a43 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 193) :=
  covered_of_runs (top_valid 193) paths_eq (by decide) (by decide)
    (fun i hi => a44 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part193
