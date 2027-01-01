import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 27 of 93 (68 runs). -/

namespace Collatz.Floor41.Part027

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  25, 153, 409, 185, 441, 377, 249, 505, 5, 261, 133, 389, 37, 293, 165, 421, 101, 357, 229, 485,
  181, 437, 117, 373, 245, 501, 29, 285, 93, 349, 477, 125, 253, 509]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  261, 0, 277, 0, 467, 434, 265, 0, 286, 429, 469, 0, 0, 251, 250, 441, 428, 0, 0, 645, 642, 435,
  0, 462, 634, 649, 0, 0, 444, 444, 439, 0, 424, 270, 260, 0, 852, 0, 849, 642, 643, 0, 0, 434,
  443, 665, 0, 664, 444, 438, 0, 0, 656, 647, 256, 0, 263, 443, 451, 0, 434, 0, 438, 247, 249, 0,
  0, 297, 274, 478, 0, 439, 652, 658, 0, 0, 440, 434, 259, 272, 0, 0, 426, 446, 0, 444, 443, 655,
  0, 651, 0, 437, 467, 251, 253, 0, 440, 0, 432, 250, 259, 0]

theorem paths_eq : openPaths subDepth (top 27) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 27) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 14 19 20 23 25 29 32 36 38 39 40 44 47 49 53 56 60 64 69 72 73 77 82
  85 87 89 92 96 100 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 27) :=
  covered_of_runs_from hV (top_valid 27) paths_eq (by decide) (by decide)
    (fun i hi => a32 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part027
