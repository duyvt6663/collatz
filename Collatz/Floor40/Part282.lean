import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 282 of 530 (88 runs). -/

namespace Collatz.Floor40.Part282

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
  317, 307, 0, 0, 204, 213, 411, 0, 424, 300, 309, 0, 0, 204, 209, 206, 213, 0, 0, 293, 297, 217,
  0, 214, 0, 205, 206, 315, 0, 295, 415, 417, 0, 0, 296, 302, 227, 0, 223, 320, 310, 0, 0, 422,
  421, 316, 0, 307, 418, 411, 0, 0, 512, 484, 315, 0, 292, 412, 392, 0, 0, 301, 299, 204, 0, 208,
  0, 450, 436, 310, 0, 294, 205, 208, 0, 0, 318, 320, 196, 0, 204, 336, 311, 0, 211, 0, 215, 0,
  214, 204, 211, 200, 0, 0, 294, 303, 301, 305, 0, 0, 218, 212, 316, 0, 311, 414, 408, 0, 0, 296,
  312, 214, 212, 0, 0, 305, 304, 214, 236, 0, 313, 0, 310, 198, 203, 0, 0, 207, 209, 202, 211, 0]

theorem paths_eq : openPaths subDepth (top 282) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 282) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 49 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 52 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 53 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 58 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 82 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 88 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 91 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 100 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 106 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 115 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 117 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 122 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 127 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 130 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 132 := forall_lt_chunk a38 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 282) :=
  covered_of_runs (top_valid 282) paths_eq (by decide) (by decide)
    (fun i hi => a39 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part282
