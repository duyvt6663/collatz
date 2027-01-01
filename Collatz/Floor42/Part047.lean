import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 47 of 171 (112 runs). -/

namespace Collatz.Floor42.Part047

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  268, 76, 332, 460, 92, 348, 220, 188, 444, 124, 380, 508, 2, 258, 130, 386, 66, 322, 194, 18,
  274, 146, 402, 82, 338, 210, 466, 50, 306, 178, 434, 114, 242, 498, 90, 346, 218, 58, 186, 442,
  122, 378, 250, 506, 14, 142, 398, 302, 174, 430, 238, 494, 62, 126, 382, 254]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 371, 357, 0, 353, 347, 543, 0, 524, 0, 348, 350, 559, 0, 532, 354, 343, 0, 0, 379, 363, 363,
  0, 355, 537, 542, 0, 0, 757, 736, 587, 0, 556, 0, 555, 547, 538, 0, 541, 744, 756, 0, 0, 553,
  544, 361, 0, 359, 555, 547, 0, 0, 350, 354, 354, 0, 358, 927, 885, 0, 0, 745, 781, 744, 0, 726,
  524, 543, 0, 0, 367, 350, 543, 0, 543, 545, 553, 0, 0, 741, 751, 551, 0, 547, 351, 352, 0, 0,
  737, 730, 543, 0, 548, 357, 350, 0, 373, 0, 364, 535, 559, 0, 551, 522, 0, 0, 381, 376, 361, 0,
  389, 0, 362, 366, 358, 340, 0, 0, 541, 548, 780, 0, 754, 552, 552, 0, 0, 361, 350, 534, 0, 532,
  349, 0, 350, 0, 345, 357, 535, 0, 545, 560, 0, 528, 532, 523, 0, 0, 761, 720, 0, 539, 564, 347,
  0, 364, 367, 0, 369, 552, 535, 0, 0, 378, 382, 345, 0, 361]

theorem paths_eq : openPaths subDepth (top 47) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 47) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 11 14 16 21 24 28 29 30 34 36 39 40 43 45 48 52 56 57 58 61 62 63 65
  66 70 72 75 79 80 81 84 88 89 90 93 98 100 103 107 112 115 119 120 122 123
  127 129 132 137 140 143 145 148 149 151 153 158 160 164 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 47) :=
  covered_of_runs_from hV (top_valid 47) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part047
