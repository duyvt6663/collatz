import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 18 of 52 (146 runs). -/

namespace Collatz.Floor36.Part018

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 96, 40, 104, 24, 56, 120, 34, 98, 18, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 14, 78, 46,
  62, 126, 1, 65, 9, 73, 25, 89, 121, 5, 69, 37, 101, 21, 85, 53, 117, 45, 109, 93, 61, 125, 3, 67,
  35, 99, 19, 83, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 47,
  111, 31, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  250, 257, 0, 0, 153, 157, 153, 0, 156, 257, 243, 0, 0, 255, 248, 247, 243, 0, 0, 359, 351, 181,
  0, 153, 258, 244, 0, 0, 253, 259, 240, 290, 0, 0, 353, 360, 354, 0, 350, 245, 241, 0, 0, 260,
  258, 146, 0, 154, 355, 353, 0, 0, 269, 248, 488, 0, 455, 372, 355, 0, 352, 367, 0, 0, 245, 252,
  278, 0, 247, 149, 157, 0, 0, 243, 256, 249, 0, 250, 156, 150, 0, 0, 204, 147, 251, 0, 256, 246,
  0, 256, 349, 353, 0, 238, 0, 248, 445, 460, 0, 0, 353, 375, 238, 0, 265, 387, 372, 0, 0, 250,
  251, 372, 0, 354, 151, 161, 0, 0, 259, 251, 0, 262, 251, 154, 0, 145, 0, 269, 262, 365, 0, 375,
  244, 260, 0, 0, 445, 453, 357, 0, 375, 250, 253, 0, 0, 376, 353, 249, 0, 269, 376, 384, 0, 247,
  0, 246, 449, 449, 0, 0, 361, 345, 264, 0, 246, 350, 346, 0, 0, 565, 555, 449, 0, 447, 448, 466,
  0, 0, 363, 366, 386, 0, 376, 243, 274, 0, 0, 247, 250, 149, 0, 167, 350, 364, 0, 0, 248, 251,
  502, 0, 487, 356, 353, 0, 0, 241, 243, 253, 241, 0, 0, 352, 369, 152, 0, 172, 251, 260, 0]

theorem paths_eq : openPaths subDepth (top 18) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 18) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 15 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 19 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 25 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 30 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 34 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 48 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 52 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 74 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 78 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 84 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 89 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 91 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 95 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 97 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 100 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 102 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 105 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 109 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 111 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 114 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 119 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 123 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 128 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 131 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 133 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 137 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 138 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 141 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 145 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 147 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 150 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 153 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 156 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 157 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 160 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 162 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 165 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 169 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 170 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 171 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 173 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 174 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 175 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 178 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 180 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 183 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 188 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 192 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 196 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 198 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 200 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 201 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 205 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 208 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 212 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 216 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 219 := forall_lt_chunk a68 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 18) :=
  covered_of_runs (top_valid 18) paths_eq (by decide) (by decide)
    (fun i hi => a69 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part018
