import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 148 of 530 (88 runs). -/

namespace Collatz.Floor40.Part148

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 12, 76, 44, 108, 28, 92, 60, 124, 70,
  38, 102, 22, 86, 54, 118, 14, 78, 110, 3, 35, 99, 51, 115, 27, 91, 59, 71, 23, 87, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  216, 201, 0, 0, 311, 325, 209, 206, 0, 0, 229, 206, 307, 0, 298, 317, 313, 0, 0, 418, 398, 217,
  0, 211, 312, 321, 0, 0, 304, 307, 421, 0, 405, 0, 214, 221, 312, 0, 347, 215, 208, 0, 0, 321,
  289, 224, 0, 226, 408, 423, 0, 0, 296, 322, 296, 0, 316, 399, 406, 0, 0, 516, 528, 404, 0, 425,
  230, 0, 208, 296, 320, 0, 0, 206, 199, 302, 0, 305, 400, 437, 0, 0, 305, 299, 224, 0, 221, 209,
  208, 0, 0, 313, 320, 223, 196, 0, 0, 300, 301, 408, 415, 0, 0, 313, 315, 0, 198, 212, 304, 0,
  321, 0, 300, 321, 227, 0, 211, 210, 200, 0, 195, 206, 0, 206, 210, 0, 0, 310, 296, 214, 204, 0]

theorem paths_eq : openPaths subDepth (top 148) = paths := by decide +kernel

theorem paths_len : paths.length = 44 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 148) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 49 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 53 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 56 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 61 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 70 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 79 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 87 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 104 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 108 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 112 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 114 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 123 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 148) :=
  covered_of_runs (top_valid 148) paths_eq (by decide) (by decide)
    (fun i hi => a41 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part148
