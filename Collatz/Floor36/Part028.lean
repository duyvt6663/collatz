import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 28 of 52 (146 runs). -/

namespace Collatz.Floor36.Part028

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76, 44,
  108, 28, 92, 60, 124, 18, 82, 10, 42, 106, 26, 90, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 110,
  62, 126, 49, 113, 9, 73, 41, 57, 121, 3, 67, 35, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 15,
  79, 31, 95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  362, 366, 0, 0, 265, 266, 249, 0, 252, 157, 155, 0, 0, 240, 251, 354, 0, 354, 461, 484, 0, 0,
  349, 360, 256, 0, 255, 346, 366, 0, 0, 270, 251, 259, 0, 261, 154, 170, 0, 0, 246, 250, 244, 247,
  0, 0, 342, 361, 475, 0, 493, 366, 359, 0, 0, 263, 250, 375, 0, 348, 350, 358, 0, 0, 487, 457,
  581, 0, 554, 456, 456, 0, 0, 450, 471, 357, 0, 344, 279, 245, 0, 0, 357, 341, 247, 244, 0, 0,
  156, 177, 0, 249, 246, 261, 253, 0, 0, 362, 361, 157, 0, 152, 246, 241, 0, 248, 238, 0, 0, 172,
  161, 283, 0, 242, 376, 345, 0, 0, 452, 448, 361, 0, 365, 256, 253, 0, 0, 341, 344, 258, 0, 255,
  385, 364, 0, 265, 0, 248, 239, 0, 268, 180, 167, 0, 0, 252, 256, 161, 0, 170, 373, 366, 0, 0,
  255, 256, 249, 0, 262, 148, 150, 0, 0, 248, 237, 357, 398, 0, 0, 248, 242, 235, 0, 259, 156, 152,
  0, 0, 247, 265, 343, 0, 349, 467, 467, 0, 0, 362, 352, 252, 0, 261, 353, 408, 0, 0, 262, 252,
  248, 0, 250, 155, 158, 0, 250, 251, 0, 0, 151, 151, 0, 348, 362, 242, 0, 262, 247, 242, 0]

theorem paths_eq : openPaths subDepth (top 28) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 28) paths groups i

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
theorem a9 : A 27 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 31 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 48 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 57 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 64 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 68 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 69 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 70 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 73 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 74 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 75 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 78 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 82 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 84 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 89 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 93 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 97 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 99 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 105 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 110 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 114 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 118 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 119 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 120 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 123 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 127 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 129 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 132 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 135 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 140 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 145 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 149 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 151 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 155 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 165 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 169 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 173 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 178 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 180 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 183 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 184 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 187 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 189 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 192 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 196 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 200 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 204 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 209 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 212 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 215 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 219 := forall_lt_chunk a69 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 28) :=
  covered_of_runs (top_valid 28) paths_eq (by decide) (by decide)
    (fun i hi => a70 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part028
