import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 0 of 52 (146 runs). -/

namespace Collatz.Floor36.Part000

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 12, 76, 28, 92, 60, 6, 70, 38, 54, 118, 46,
  110, 1, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53,
  117, 45, 109, 29, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 107, 59, 123, 7, 39, 103, 23,
  87, 15, 79]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  346, 0, 380, 246, 294, 0, 0, 250, 260, 150, 0, 141, 244, 241, 0, 0, 370, 378, 465, 0, 459, 370,
  351, 0, 0, 287, 265, 388, 0, 358, 271, 255, 0, 0, 246, 256, 154, 0, 162, 260, 0, 254, 154, 160,
  0, 372, 344, 0, 0, 251, 245, 241, 0, 245, 376, 0, 353, 237, 232, 0, 0, 274, 250, 155, 0, 143,
  262, 235, 0, 247, 255, 0, 0, 153, 149, 250, 249, 0, 259, 0, 247, 345, 347, 0, 0, 477, 479, 355,
  0, 383, 258, 259, 0, 0, 367, 357, 401, 0, 355, 447, 450, 0, 0, 576, 568, 480, 0, 443, 461, 461,
  0, 0, 340, 369, 238, 0, 261, 365, 355, 0, 0, 356, 349, 472, 0, 443, 352, 411, 0, 0, 252, 245,
  361, 0, 352, 255, 246, 0, 0, 245, 251, 155, 0, 156, 144, 0, 154, 247, 237, 0, 0, 253, 256, 288,
  250, 0, 0, 363, 404, 269, 0, 246, 157, 176, 0, 0, 259, 251, 365, 0, 359, 461, 475, 0, 0, 392,
  348, 245, 0, 255, 363, 350, 0, 0, 252, 262, 350, 0, 374, 0, 252, 248, 0, 249, 242, 166, 0, 177,
  250, 255, 0, 239, 0, 276, 353, 361, 0, 0, 148, 157, 253, 0, 251, 248, 0, 250, 149, 159, 0]

theorem paths_eq : openPaths subDepth (top 0) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 0) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 21 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 27 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 50 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 57 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 66 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 82 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 85 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 86 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 87 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 90 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 94 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 96 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 99 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 103 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 105 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 108 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 109 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 112 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 114 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 117 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 121 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 123 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 125 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 127 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 131 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 134 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 136 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 141 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 147 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 152 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 159 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 163 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 168 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 172 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 175 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 177 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 180 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 184 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 186 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 190 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 194 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 198 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 203 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 205 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 210 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 215 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 219 := forall_lt_chunk a68 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 0) :=
  covered_of_runs (top_valid 0) paths_eq (by decide) (by decide)
    (fun i hi => a69 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part000
