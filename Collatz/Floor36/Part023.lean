import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 23 of 52 (118 runs). -/

namespace Collatz.Floor36.Part023

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 96, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 12, 76, 108, 60, 124, 1, 65, 33, 97, 17,
  81, 49, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 77, 45, 109, 29, 93, 3,
  67, 35, 99, 19, 83, 51, 115, 43, 107, 27, 59, 123]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  251, 0, 246, 161, 161, 0, 248, 0, 239, 359, 364, 0, 0, 254, 256, 245, 0, 250, 355, 343, 0, 0,
  163, 153, 253, 0, 248, 243, 249, 0, 0, 358, 366, 356, 0, 350, 451, 454, 0, 253, 239, 0, 0, 351,
  357, 250, 242, 0, 252, 237, 0, 0, 171, 166, 0, 345, 349, 446, 0, 475, 353, 364, 0, 0, 252, 254,
  365, 0, 358, 263, 232, 0, 0, 267, 247, 369, 389, 0, 0, 467, 447, 370, 0, 364, 242, 247, 0, 0,
  483, 464, 569, 0, 548, 382, 371, 0, 0, 516, 449, 255, 0, 255, 354, 403, 0, 0, 153, 155, 242, 0,
  257, 255, 245, 0, 0, 347, 342, 360, 0, 362, 475, 462, 0, 261, 0, 257, 354, 392, 0, 0, 270, 266,
  262, 0, 247, 161, 144, 0, 372, 358, 0, 0, 474, 453, 372, 0, 386, 261, 250, 0, 0, 351, 387, 261,
  0, 248, 247, 248, 0, 0, 146, 166, 0, 165, 152, 254, 0, 266, 266, 247, 0, 249, 0, 275, 373, 349, 0]

theorem paths_eq : openPaths subDepth (top 23) = paths := by decide +kernel

theorem paths_len : paths.length = 59 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 23) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 60 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 64 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 66 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 74 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 76 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 79 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 93 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 97 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 98 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 101 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 103 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 108 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 112 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 116 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 119 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 120 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 125 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 127 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 131 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 135 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 139 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 142 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 143 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 144 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 147 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 151 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 153 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 157 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 164 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 168 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 173 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 175 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 177 := forall_lt_chunk a58 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 23) :=
  covered_of_runs (top_valid 23) paths_eq (by decide) (by decide)
    (fun i hi => a59 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part023
