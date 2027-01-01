import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 66 of 93 (68 runs). -/

namespace Collatz.Floor41.Part066

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  147, 403, 339, 211, 467, 115, 371, 499, 87, 215, 471, 55, 311, 439, 247, 503, 143, 399, 79, 335,
  207, 463, 95, 351, 223, 479, 63, 319, 191, 447, 127, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  438, 0, 447, 270, 268, 0, 432, 0, 429, 639, 664, 0, 0, 449, 450, 434, 438, 0, 0, 276, 258, 280,
  262, 0, 256, 0, 277, 0, 449, 450, 275, 0, 253, 441, 432, 0, 0, 696, 641, 436, 439, 0, 429, 431,
  0, 0, 254, 258, 0, 455, 457, 256, 0, 248, 248, 250, 0, 0, 448, 434, 652, 0, 641, 443, 435, 0, 0,
  440, 444, 270, 0, 286, 439, 449, 0, 0, 643, 678, 459, 0, 435, 649, 644, 0, 0, 258, 277, 427, 0,
  471, 457, 434, 0, 0, 667, 658, 674, 0, 642, 837, 887, 0]

theorem paths_eq : openPaths subDepth (top 66) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 66) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 9 10 14 16 21 28 30 34 38 40 43 49 51 58 60 62 64 68 72 76 77 80 82 86
  89 91 95 96 98 99 100 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 66) :=
  covered_of_runs_from hV (top_valid 66) paths_eq (by decide) (by decide)
    (fun i hi => a33 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part066
