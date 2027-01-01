import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 33 of 171 (112 runs). -/

namespace Collatz.Floor42.Part033

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  77, 205, 461, 45, 301, 365, 237, 493, 317, 189, 445, 125, 3, 259, 131, 387, 67, 323, 195, 451,
  35, 291, 163, 419, 99, 355, 483, 51, 179, 435, 115, 371, 243, 499, 75, 203, 459, 43, 299, 427,
  107, 363, 235, 491, 431, 111, 239, 495, 31, 287, 159, 95, 351, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  355, 358, 0, 359, 0, 378, 529, 585, 0, 0, 396, 372, 542, 0, 533, 569, 548, 0, 0, 559, 545, 774,
  0, 735, 378, 355, 0, 0, 536, 545, 359, 0, 362, 361, 355, 0, 0, 739, 758, 557, 0, 531, 776, 738,
  0, 0, 917, 920, 563, 0, 559, 768, 750, 0, 0, 550, 534, 367, 0, 354, 743, 751, 0, 0, 558, 568,
  347, 0, 372, 550, 520, 0, 0, 365, 358, 580, 0, 528, 0, 385, 374, 0, 351, 364, 381, 365, 0, 0,
  549, 537, 765, 0, 762, 579, 544, 0, 0, 379, 387, 537, 0, 547, 0, 397, 359, 352, 347, 0, 0, 574,
  553, 367, 0, 352, 558, 546, 0, 360, 0, 345, 371, 381, 0, 0, 562, 538, 541, 0, 578, 790, 733, 0,
  352, 362, 0, 0, 354, 369, 374, 353, 0, 0, 532, 589, 547, 0, 550, 762, 735, 0, 0, 531, 542, 537,
  549, 0, 0, 361, 366, 357, 368, 0, 0, 543, 541, 354, 0, 353]

theorem paths_eq : openPaths subDepth (top 33) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 33) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 14 16 20 21 23 25 29 32 37 38 39 42 43 46 47 48 51 52 55 57 60 61
  64 66 69 73 75 79 83 88 90 92 93 97 99 103 106 110 113 115 119 124 126 129
  130 133 138 142 144 147 148 151 153 157 160 164 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 33) :=
  covered_of_runs_from hV (top_valid 33) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part033
