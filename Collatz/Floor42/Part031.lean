import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 31 of 171 (112 runs). -/

namespace Collatz.Floor42.Part031

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  37, 293, 165, 485, 149, 405, 85, 341, 213, 53, 309, 437, 275, 147, 403, 83, 339, 211, 467, 51,
  307, 435, 11, 267, 139, 395, 331, 203, 459, 43, 299, 171, 427, 107, 363, 235, 491, 27, 283, 411,
  91, 347, 219, 475, 7, 135, 391, 199, 455, 103, 359, 231, 279, 87, 343, 471]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 545, 543, 349, 0, 354, 363, 362, 0, 350, 0, 353, 539, 0, 545, 348, 365, 0, 0, 536, 542, 720,
  0, 725, 540, 546, 0, 352, 0, 353, 538, 578, 0, 348, 0, 353, 354, 0, 360, 553, 577, 0, 0, 391,
  363, 548, 0, 546, 729, 737, 0, 0, 541, 545, 354, 0, 347, 363, 345, 0, 0, 530, 541, 349, 354, 0,
  367, 0, 370, 564, 523, 0, 0, 570, 550, 792, 0, 716, 0, 364, 355, 541, 0, 534, 343, 361, 0, 0,
  547, 555, 362, 0, 375, 740, 739, 0, 0, 538, 558, 544, 0, 557, 738, 738, 0, 0, 906, 918, 773, 0,
  765, 349, 350, 0, 0, 540, 549, 357, 366, 0, 0, 353, 362, 552, 0, 563, 561, 526, 0, 0, 772, 721,
  0, 541, 608, 742, 735, 0, 0, 525, 551, 0, 348, 362, 541, 0, 551, 0, 549, 547, 385, 0, 362, 368,
  352, 0, 348, 374, 0, 367, 353, 0, 0, 551, 535, 361, 374, 0]

theorem paths_eq : openPaths subDepth (top 31) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 31) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 12 15 19 21 23 24 27 30 33 38 40 44 47 48 49 52 54 58 62 64 69 73 75
  77 80 83 85 89 92 94 97 99 102 103 106 107 108 110 112 116 118 123 126 130
  131 133 135 136 139 142 144 148 150 154 159 163 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 31) :=
  covered_of_runs_from hV (top_valid 31) paths_eq (by decide) (by decide)
    (fun i hi => a60 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part031
