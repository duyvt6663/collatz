import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 36 of 52 (60 runs). -/

namespace Collatz.Floor36.Part036

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 48, 112, 40, 104, 65, 33, 97, 17, 81, 9, 73, 3, 67, 35, 99, 19, 83, 51, 115, 27, 91,
  59, 39, 103, 87, 55, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  238, 0, 249, 351, 356, 0, 253, 0, 250, 246, 0, 252, 172, 167, 0, 158, 153, 0, 0, 240, 256, 0,
  253, 263, 346, 0, 356, 256, 274, 0, 0, 248, 238, 175, 0, 148, 172, 0, 158, 241, 244, 0, 253, 0,
  263, 358, 356, 0, 0, 354, 347, 454, 0, 452, 154, 153, 0, 0, 255, 249, 355, 0, 356, 288, 248, 0,
  368, 0, 361, 246, 292, 0, 0, 246, 263, 246, 0, 246, 151, 154, 0, 248, 0, 256, 336, 358, 0, 0,
  242, 260]

theorem paths_eq : openPaths subDepth (top 36) = paths := by decide +kernel

theorem paths_len : paths.length = 30 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 36) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 38 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 42 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 45 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 49 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 51 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 58 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 74 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 78 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 83 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 85 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 36) :=
  covered_of_runs (top_valid 36) paths_eq (by decide) (by decide)
    (fun i hi => a25 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part036
