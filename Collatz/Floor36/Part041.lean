import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 41 of 52 (146 runs). -/

namespace Collatz.Floor36.Part041

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 36, 100, 84, 52, 116, 12, 76, 44,
  108, 28, 92, 60, 124, 2, 66, 34, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 14, 78, 30,
  94, 62, 37, 101, 45, 109, 93, 61, 125, 3, 67, 19, 83, 115, 39, 103, 87, 55, 119, 15, 79, 47, 111,
  31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  456, 439, 0, 0, 364, 357, 521, 0, 448, 557, 556, 0, 0, 352, 378, 458, 0, 447, 358, 379, 0, 0,
  252, 259, 393, 0, 366, 451, 453, 0, 0, 359, 393, 274, 0, 250, 362, 351, 0, 0, 264, 260, 254, 0,
  255, 245, 246, 0, 0, 146, 155, 250, 263, 0, 0, 351, 357, 279, 0, 258, 240, 248, 0, 0, 358, 390,
  166, 0, 163, 251, 260, 0, 0, 247, 246, 380, 0, 357, 355, 373, 0, 0, 459, 482, 359, 0, 353, 261,
  240, 0, 0, 239, 247, 162, 0, 144, 250, 255, 0, 0, 371, 367, 468, 0, 465, 354, 382, 0, 0, 260,
  247, 368, 0, 354, 241, 241, 0, 0, 254, 241, 152, 0, 154, 148, 173, 0, 0, 257, 247, 266, 0, 245,
  163, 168, 0, 347, 382, 0, 0, 251, 244, 247, 0, 246, 0, 138, 159, 269, 0, 252, 249, 258, 0, 0,
  145, 157, 244, 258, 0, 0, 340, 351, 252, 0, 254, 157, 159, 0, 0, 270, 258, 0, 234, 257, 352, 0,
  358, 0, 258, 252, 265, 252, 0, 0, 145, 158, 257, 244, 0, 0, 348, 349, 241, 0, 250, 238, 238, 0,
  0, 348, 357, 162, 0, 149, 243, 246, 0, 0, 259, 237, 369, 0, 368, 362, 370, 0, 0, 452, 477]

theorem paths_eq : openPaths subDepth (top 41) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 41) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 6 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 8 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 9 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 10 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 13 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 15 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 17 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 18 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 22 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 24 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 27 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 28 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 31 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 33 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 36 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 40 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 44 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 49 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 52 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 56 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 59 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 64 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 66 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 70 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 75 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 78 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 82 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 83 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 84 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 87 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 92 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 96 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 100 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 102 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 104 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 105 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 109 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 111 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 114 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 119 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 124 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 129 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 133 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 136 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 140 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 145 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 161 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 164 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 169 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 173 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 176 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 179 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 184 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 187 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 191 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 194 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 199 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 201 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 208 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 210 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 213 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 217 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 218 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 219 := forall_lt_chunk a68 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 41) :=
  covered_of_runs (top_valid 41) paths_eq (by decide) (by decide)
    (fun i hi => a69 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part041
