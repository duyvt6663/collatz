import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 53 of 93 (68 runs). -/

namespace Collatz.Floor41.Part053

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  3, 259, 387, 195, 451, 35, 163, 419, 7, 263, 135, 39, 295, 103, 359, 487, 15, 271, 143, 399, 47,
  303, 175, 431, 111, 367, 239, 495, 191, 447, 127, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  441, 428, 0, 0, 660, 646, 448, 440, 0, 456, 456, 0, 0, 309, 262, 287, 0, 263, 0, 442, 442, 263,
  0, 255, 0, 253, 254, 443, 0, 452, 283, 256, 0, 264, 273, 0, 0, 433, 440, 0, 433, 448, 661, 0,
  653, 0, 443, 452, 644, 643, 0, 0, 437, 440, 442, 0, 443, 248, 257, 0, 842, 0, 873, 700, 659, 0,
  0, 470, 441, 652, 0, 643, 431, 433, 0, 0, 676, 681, 263, 0, 276, 439, 441, 0, 437, 0, 479, 265,
  258, 0, 0, 255, 260, 440, 0, 437, 655, 654, 0, 0, 433, 449]

theorem paths_eq : openPaths subDepth (top 53) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 53) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 5 7 10 15 20 25 29 33 38 41 44 47 49 53 56 60 62 63 64 68 71 73 77 80
  84 87 93 96 97 101 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 53) :=
  covered_of_runs_from hV (top_valid 53) paths_eq (by decide) (by decide)
    (fun i hi => a32 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part053
