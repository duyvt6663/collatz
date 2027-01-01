import Collatz.Floor41.Defs

/-! Packed sieve from `2 ^ 40` to `2 ^ 41`: generated kernel checks, node 12 of 93 (68 runs). -/

namespace Collatz.Floor41.Part012

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor41

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 144, 48, 304, 112, 368, 496, 8, 264, 136, 392, 200, 456, 24, 280, 152, 408, 56, 312,
  184, 440, 120, 376, 248, 504, 12, 268, 396, 204, 460, 44, 172, 428]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  258, 258, 0, 0, 440, 441, 264, 0, 271, 266, 0, 257, 436, 473, 0, 458, 448, 0, 0, 637, 665, 442,
  451, 0, 0, 445, 434, 653, 0, 689, 271, 261, 0, 0, 439, 431, 0, 431, 435, 261, 0, 259, 641, 0,
  644, 462, 444, 0, 0, 441, 433, 275, 0, 268, 0, 856, 844, 664, 0, 647, 459, 441, 0, 0, 646, 635,
  471, 0, 429, 661, 633, 0, 0, 258, 270, 447, 0, 439, 431, 0, 433, 656, 655, 0, 445, 0, 447, 444,
  0, 451, 254, 243, 0, 0, 271, 244, 442, 451, 0, 0, 254, 281]

theorem paths_eq : openPaths subDepth (top 12) = paths := by decide +kernel

theorem paths_len : paths.length = 34 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 12) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 9 13 16 20 22 26 29 31 37 41 44 46 50 55 56 57 59 61 65 68 70 74 78 81
  82 86 89 94 97 102

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 12) :=
  covered_of_runs_from hV (top_valid 12) paths_eq (by decide) (by decide)
    (fun i hi => a31 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor41.Part012
