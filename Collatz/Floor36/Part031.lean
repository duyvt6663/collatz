import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 31 of 52 (146 runs). -/

namespace Collatz.Floor36.Part031

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 40, 104, 24, 88, 4, 68, 36, 52, 116, 22, 86, 14, 46, 110, 30,
  94, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 105, 25, 89, 57, 121, 5, 37, 101, 21, 85, 13, 77, 45,
  109, 29, 93, 61, 125, 35, 99, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 55, 119, 15, 79,
  111, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  365, 346, 0, 0, 269, 242, 261, 0, 241, 147, 152, 0, 0, 385, 346, 267, 0, 244, 443, 471, 0, 0,
  355, 368, 257, 0, 238, 0, 239, 237, 358, 0, 406, 154, 160, 0, 0, 258, 247, 0, 344, 348, 242, 0,
  241, 262, 244, 0, 0, 147, 150, 265, 0, 243, 0, 246, 247, 153, 0, 143, 245, 0, 254, 0, 247, 247,
  345, 0, 350, 151, 153, 0, 0, 251, 260, 0, 483, 474, 341, 0, 380, 263, 245, 0, 0, 378, 379, 551,
  0, 563, 489, 464, 0, 0, 461, 439, 354, 0, 381, 272, 289, 0, 0, 360, 370, 266, 244, 0, 0, 256,
  264, 372, 0, 346, 345, 343, 0, 0, 453, 445, 251, 0, 248, 0, 248, 254, 358, 0, 359, 148, 165, 0,
  0, 245, 236, 0, 373, 367, 258, 0, 243, 458, 456, 0, 0, 349, 361, 262, 0, 259, 147, 163, 0, 0,
  240, 242, 353, 0, 353, 246, 0, 243, 164, 157, 0, 251, 0, 257, 351, 358, 0, 0, 250, 252, 255, 0,
  248, 366, 366, 0, 0, 152, 146, 254, 0, 257, 258, 244, 0, 0, 340, 367, 367, 0, 353, 458, 467, 0,
  0, 152, 146, 252, 0, 247, 253, 257, 0, 0, 352, 360, 247, 246, 0, 252, 248, 0, 0, 146, 144]

theorem paths_eq : openPaths subDepth (top 31) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 31) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 24 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 32 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 42 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 74 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 85 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 87 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 89 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 90 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 91 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 126 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 129 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 138 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 141 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 142 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 145 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 147 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 151 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 156 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 159 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 163 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 168 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 172 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 176 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 178 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 183 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 187 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 191 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 194 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 195 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 196 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 201 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 205 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 209 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 211 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 217 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 219 := forall_lt_chunk a66 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 31) :=
  covered_of_runs (top_valid 31) paths_eq (by decide) (by decide)
    (fun i hi => a67 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part031
