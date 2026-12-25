import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 1 of 52 (146 runs). -/

namespace Collatz.Floor36.Part001

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 24, 88, 56, 36, 100, 84, 52, 116, 6, 70, 14, 78, 30, 94,
  62, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 57, 121, 5, 69, 21, 85, 53, 13, 77, 45,
  109, 29, 93, 61, 125, 3, 35, 99, 19, 83, 11, 75, 43, 107, 27, 91, 59, 123, 39, 103, 47, 111, 31,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  239, 264, 0, 0, 350, 359, 369, 0, 356, 469, 448, 0, 0, 155, 154, 262, 0, 242, 366, 375, 0, 0,
  256, 250, 253, 0, 260, 148, 153, 0, 355, 364, 0, 0, 248, 246, 251, 0, 237, 252, 257, 0, 0, 156,
  154, 237, 243, 0, 0, 356, 364, 243, 0, 256, 158, 150, 0, 0, 252, 270, 266, 0, 242, 151, 145, 0,
  353, 366, 0, 0, 252, 242, 271, 0, 245, 0, 466, 470, 554, 0, 551, 373, 366, 0, 0, 458, 464, 347,
  0, 376, 247, 276, 0, 0, 466, 455, 358, 0, 363, 358, 355, 0, 0, 249, 249, 452, 0, 462, 383, 376,
  0, 0, 243, 236, 250, 243, 0, 0, 351, 357, 258, 0, 249, 148, 147, 0, 356, 355, 0, 0, 243, 250,
  251, 0, 243, 0, 155, 151, 250, 0, 256, 355, 352, 0, 0, 259, 247, 356, 0, 363, 458, 478, 0, 0,
  343, 364, 265, 0, 242, 254, 271, 0, 245, 0, 257, 351, 363, 0, 0, 149, 166, 252, 0, 255, 352, 0,
  349, 258, 252, 0, 0, 448, 460, 361, 0, 369, 259, 243, 0, 0, 147, 155, 265, 0, 244, 342, 366, 0,
  251, 258, 0, 0, 159, 147, 160, 0, 153, 246, 246, 0, 0, 246, 244, 268, 240, 0, 0, 389, 359]

theorem paths_eq : openPaths subDepth (top 1) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 1) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 18 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 51 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 64 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 76 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 80 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 81 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 85 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 86 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 105 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 108 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 112 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 115 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 126 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 130 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 134 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 140 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 142 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 146 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 149 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 150 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 151 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 156 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 160 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 165 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 169 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 173 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 176 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 178 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 182 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 183 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 186 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 191 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 195 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 198 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 203 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 208 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 213 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 217 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 219 := forall_lt_chunk a67 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 1) :=
  covered_of_runs (top_valid 1) paths_eq (by decide) (by decide)
    (fun i hi => a68 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part001
