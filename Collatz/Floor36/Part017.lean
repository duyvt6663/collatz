import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 17 of 52 (146 runs). -/

namespace Collatz.Floor36.Part017

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 8, 72, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 26, 90, 122, 38, 102, 22, 54,
  118, 1, 65, 97, 49, 113, 41, 105, 69, 37, 101, 21, 85, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 91, 59, 123, 7, 71, 23, 87, 119, 15, 79, 47, 111, 31,
  95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  241, 250, 0, 252, 0, 252, 357, 356, 0, 0, 170, 143, 257, 0, 262, 258, 0, 266, 156, 163, 0, 361,
  0, 356, 244, 251, 0, 0, 475, 463, 362, 0, 353, 247, 267, 0, 0, 159, 159, 257, 0, 243, 368, 344,
  0, 0, 160, 158, 264, 0, 258, 256, 0, 243, 352, 349, 0, 282, 0, 253, 146, 0, 144, 258, 235, 0, 0,
  250, 253, 258, 254, 0, 0, 363, 350, 0, 248, 251, 358, 0, 364, 0, 234, 234, 0, 235, 262, 152, 0,
  157, 183, 0, 154, 256, 245, 0, 262, 253, 0, 0, 362, 353, 246, 0, 245, 242, 250, 0, 0, 151, 147,
  0, 255, 247, 351, 0, 356, 352, 373, 0, 0, 477, 454, 164, 0, 145, 255, 270, 0, 0, 372, 364, 248,
  0, 243, 563, 582, 0, 0, 456, 451, 464, 0, 452, 365, 382, 0, 0, 248, 249, 355, 0, 344, 350, 343,
  0, 0, 442, 467, 239, 0, 249, 375, 363, 0, 0, 366, 351, 459, 0, 443, 0, 250, 246, 385, 0, 349,
  252, 243, 0, 0, 161, 152, 254, 0, 251, 241, 0, 244, 367, 368, 0, 247, 0, 263, 247, 259, 0, 0,
  160, 157, 260, 0, 255, 377, 340, 0, 0, 462, 460, 348, 0, 369, 257, 239, 0, 0, 350, 393]

theorem paths_eq : openPaths subDepth (top 17) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 17) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 70 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 74 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 93 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 97 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 101 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 104 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 109 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 114 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 117 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 121 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 122 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 126 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 130 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 132 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 135 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 136 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 139 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 140 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 141 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 143 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 144 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 148 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 150 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 153 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 157 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 158 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 161 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 163 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 167 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 168 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 170 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 173 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 176 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 178 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 183 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 188 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 190 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 194 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 199 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 203 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 205 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 208 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 209 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 210 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 213 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 217 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 219 := forall_lt_chunk a68 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 17) :=
  covered_of_runs (top_valid 17) paths_eq (by decide) (by decide)
    (fun i hi => a69 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part017
