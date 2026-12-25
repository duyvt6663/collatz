import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 301 of 530 (88 runs). -/

namespace Collatz.Floor40.Part301

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 72, 40, 104, 24, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92, 60, 124, 6,
  70, 38, 102, 22, 86, 118, 30, 62, 126, 35, 99, 19, 83, 51, 11, 75, 107, 7, 71, 39, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  304, 0, 297, 198, 208, 0, 0, 424, 423, 319, 0, 299, 205, 212, 0, 231, 0, 199, 303, 299, 0, 0,
  208, 228, 209, 211, 0, 0, 307, 338, 421, 0, 412, 330, 315, 0, 0, 225, 227, 295, 0, 323, 437, 420,
  0, 0, 310, 304, 413, 0, 451, 497, 494, 0, 0, 301, 299, 405, 0, 419, 316, 317, 0, 0, 208, 200,
  416, 413, 0, 0, 337, 307, 207, 0, 207, 305, 324, 0, 0, 222, 201, 314, 0, 339, 0, 204, 209, 210,
  204, 0, 221, 0, 230, 320, 315, 0, 298, 0, 296, 211, 201, 0, 0, 305, 295, 420, 0, 417, 303, 316,
  0, 196, 0, 208, 313, 309, 0, 201, 0, 218, 0, 295, 312, 196, 0, 211, 195, 255, 0, 220, 0, 207]

theorem paths_eq : openPaths subDepth (top 301) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 301) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 29 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 42 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 52 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 56 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 59 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 61 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 66 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 75 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 79 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 83 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 87 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 92 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 94 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 98 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 103 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 105 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 114 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 117 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 122 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 126 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 131 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 132 := forall_lt_chunk a38 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 301) :=
  covered_of_runs (top_valid 301) paths_eq (by decide) (by decide)
    (fun i hi => a39 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part301
