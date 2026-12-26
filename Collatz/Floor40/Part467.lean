import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 467 of 530 (96 runs). -/

namespace Collatz.Floor40.Part467

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 8, 72, 40, 104, 24, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28,
  92, 60, 124, 6, 70, 38, 102, 22, 86, 118, 30, 62, 126, 35, 99, 19, 83, 51, 11, 75, 107, 7, 71,
  39, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  210, 199, 0, 0, 301, 317, 223, 0, 200, 247, 208, 0, 0, 334, 317, 205, 0, 232, 432, 431, 0, 0,
  294, 301, 214, 0, 220, 0, 198, 202, 312, 0, 300, 215, 201, 0, 209, 0, 214, 288, 304, 0, 0, 437,
  435, 327, 0, 311, 225, 201, 0, 0, 333, 315, 405, 0, 429, 299, 333, 0, 0, 415, 429, 511, 0, 548,
  308, 313, 0, 0, 402, 410, 302, 0, 301, 209, 208, 0, 412, 0, 414, 304, 312, 0, 0, 222, 221, 296,
  0, 301, 224, 219, 0, 0, 341, 296, 212, 232, 0, 205, 0, 207, 0, 212, 232, 299, 0, 311, 0, 313,
  305, 205, 0, 227, 330, 298, 0, 0, 408, 420, 325, 0, 320, 0, 218, 201, 297, 0, 305, 0, 227, 210,
  337, 298, 0, 0, 199, 217, 207, 0, 216, 0, 211, 215]

theorem paths_eq : openPaths subDepth (top 467) = paths := by decide +kernel

theorem paths_len : paths.length = 48 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 467) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 52 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 66 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 82 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 95 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 107 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 114 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 118 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 126 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 138 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 143 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 467) :=
  covered_of_runs (top_valid 467) paths_eq (by decide) (by decide)
    (fun i hi => a43 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part467
