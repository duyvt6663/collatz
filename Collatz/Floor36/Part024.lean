import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 24 of 52 (60 runs). -/

namespace Collatz.Floor36.Part024

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 68, 12, 76, 28, 92, 124, 37, 101, 45, 109, 93, 61, 125, 3, 67, 19, 83, 115, 87, 55, 119, 15,
  79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  257, 262, 0, 0, 151, 156, 159, 0, 168, 234, 248, 0, 254, 246, 0, 0, 369, 372, 262, 259, 0, 158,
  169, 0, 0, 281, 245, 254, 0, 234, 155, 169, 0, 246, 0, 243, 347, 351, 0, 0, 250, 249, 161, 0,
  158, 265, 253, 0, 245, 256, 0, 0, 359, 383, 242, 248, 0, 237, 0, 265, 360, 369, 0, 0, 248, 255,
  250, 0, 251, 363, 352, 0, 0, 152, 154, 259, 0, 257, 246, 237, 0, 0, 363, 354, 376, 0, 358, 447,
  469, 0]

theorem paths_eq : openPaths subDepth (top 24) = paths := by decide +kernel

theorem paths_len : paths.length = 30 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 24) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 16 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 27 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 31 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 36 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 40 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 44 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 48 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 52 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 54 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 59 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 61 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 65 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 69 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 73 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 77 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 82 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 84 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 87 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 88 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 90 := forall_lt_chunk a23 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 24) :=
  covered_of_runs (top_valid 24) paths_eq (by decide) (by decide)
    (fun i hi => a24 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part024
