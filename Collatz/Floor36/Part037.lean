import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 37 of 52 (60 runs). -/

namespace Collatz.Floor36.Part037

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 8, 72, 2, 66, 34, 98, 18, 82, 50, 114, 26, 90, 122, 38, 102, 22, 54, 118, 39,
  103, 47, 111, 31, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  251, 0, 258, 0, 267, 249, 350, 0, 354, 151, 160, 0, 0, 244, 252, 0, 259, 242, 148, 0, 153, 0,
  359, 358, 239, 0, 254, 454, 448, 0, 0, 370, 354, 250, 0, 255, 179, 153, 0, 0, 255, 260, 368, 0,
  369, 0, 250, 240, 365, 0, 380, 0, 239, 262, 0, 149, 143, 261, 0, 253, 259, 252, 0, 243, 0, 255,
  388, 362, 0, 253, 0, 258, 162, 153, 0, 0, 156, 188, 257, 0, 254, 266, 252, 0, 236, 0, 249, 350,
  357, 0]

theorem paths_eq : openPaths subDepth (top 37) = paths := by decide +kernel

theorem paths_len : paths.length = 30 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 37) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 22 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 80 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 84 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 87 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 90 := forall_lt_chunk a23 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 37) :=
  covered_of_runs (top_valid 37) paths_eq (by decide) (by decide)
    (fun i hi => a24 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part037
