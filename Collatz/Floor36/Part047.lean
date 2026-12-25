import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 47 of 52 (146 runs). -/

namespace Collatz.Floor36.Part047

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 16, 80, 48, 56, 120, 36, 100, 20, 52, 116, 12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34,
  98, 18, 82, 50, 114, 10, 74, 42, 26, 90, 58, 122, 70, 38, 102, 22, 86, 14, 78, 46, 110, 30, 94,
  62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 73, 41, 105, 25, 89, 5, 69, 101, 53, 117, 23, 87, 79,
  47, 111, 31, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  255, 238, 0, 0, 163, 161, 0, 342, 363, 258, 0, 255, 249, 247, 0, 248, 0, 266, 161, 156, 0, 165,
  152, 0, 0, 259, 247, 254, 0, 248, 0, 254, 257, 350, 0, 363, 351, 342, 0, 0, 259, 252, 261, 0,
  237, 149, 176, 0, 0, 354, 354, 278, 0, 243, 458, 487, 0, 0, 378, 359, 364, 0, 361, 466, 474, 0,
  0, 350, 370, 257, 0, 254, 476, 463, 0, 0, 535, 572, 364, 0, 374, 466, 472, 0, 0, 351, 370, 250,
  0, 237, 255, 236, 0, 362, 0, 369, 263, 252, 0, 0, 463, 441, 348, 0, 353, 0, 261, 264, 361, 0,
  364, 265, 243, 0, 0, 250, 266, 151, 0, 157, 264, 0, 268, 357, 351, 0, 0, 387, 341, 462, 0, 452,
  154, 156, 0, 0, 258, 257, 381, 0, 368, 246, 249, 0, 0, 257, 252, 368, 0, 353, 152, 159, 0, 0,
  254, 246, 258, 0, 246, 402, 386, 0, 0, 360, 351, 456, 0, 469, 0, 251, 256, 363, 0, 345, 250, 255,
  0, 0, 239, 241, 153, 0, 177, 250, 0, 252, 349, 369, 0, 245, 0, 268, 254, 0, 236, 156, 160, 0,
  143, 0, 155, 253, 258, 0, 0, 248, 255, 390, 0, 348, 256, 272, 0, 0, 255, 252, 152, 0, 147]

theorem paths_eq : openPaths subDepth (top 47) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 47) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 26 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 31 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 33 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 49 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 51 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 64 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 72 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 82 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 85 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 87 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 91 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 95 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 97 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 101 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 104 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 107 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 110 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 112 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 117 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 124 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 128 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 129 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 131 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 136 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 138 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 146 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 158 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 160 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 164 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 165 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 167 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 170 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 173 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 175 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 180 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 185 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 187 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 191 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 195 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 201 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 206 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 209 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 211 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 216 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 219 := forall_lt_chunk a68 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 47) :=
  covered_of_runs (top_valid 47) paths_eq (by decide) (by decide)
    (fun i hi => a69 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part047
