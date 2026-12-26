import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 425 of 530 (88 runs). -/

namespace Collatz.Floor40.Part425

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 72, 40, 24, 88, 56, 120, 4, 68, 36, 100, 20, 52, 116, 12, 76, 44, 108, 28, 92, 60, 124, 6, 38,
  102, 22, 86, 54, 118, 14, 78, 46, 67, 35, 99, 51, 115, 27, 91, 123, 7, 23, 87, 55]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 327, 327, 210, 0, 193, 219, 210, 0, 323, 0, 298, 223, 222, 0, 0, 410, 409, 303, 0, 308, 305,
  313, 0, 0, 212, 218, 416, 0, 396, 323, 300, 0, 0, 216, 205, 216, 195, 0, 0, 316, 303, 214, 0,
  205, 300, 301, 0, 0, 289, 325, 429, 0, 411, 440, 405, 0, 0, 318, 347, 425, 0, 409, 509, 507, 0,
  202, 0, 235, 0, 197, 217, 294, 0, 299, 408, 426, 0, 0, 300, 332, 213, 0, 207, 312, 310, 0, 0,
  316, 310, 202, 0, 202, 212, 216, 0, 333, 310, 0, 0, 301, 322, 410, 0, 440, 313, 0, 318, 218, 216,
  0, 209, 0, 216, 322, 323, 0, 218, 0, 221, 200, 201, 0, 0, 304, 315, 207, 0, 215, 197, 201, 0]

theorem paths_eq : openPaths subDepth (top 425) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 425) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 31 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 53 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 54 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 88 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 97 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 101 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 104 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 111 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 120 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 129 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 425) :=
  covered_of_runs (top_valid 425) paths_eq (by decide) (by decide)
    (fun i hi => a41 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part425
