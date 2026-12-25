import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 29 of 52 (146 runs). -/

namespace Collatz.Floor36.Part029

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 40, 104, 24, 88, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 108,
  28, 92, 60, 124, 2, 66, 18, 82, 114, 58, 122, 38, 102, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62,
  126, 33, 97, 17, 49, 113, 25, 89, 3, 67, 35, 99, 19, 83, 51, 115, 11, 43, 107, 27, 91, 7, 71, 39,
  55, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  354, 0, 377, 234, 240, 0, 0, 266, 252, 159, 0, 160, 355, 350, 0, 0, 240, 258, 456, 0, 453, 350,
  351, 0, 0, 255, 235, 252, 242, 0, 0, 361, 356, 155, 0, 165, 264, 251, 0, 451, 459, 0, 0, 386,
  363, 278, 0, 271, 346, 361, 0, 0, 557, 550, 485, 0, 435, 467, 444, 0, 0, 347, 347, 255, 0, 245,
  375, 347, 0, 258, 0, 245, 256, 245, 0, 0, 361, 372, 358, 0, 358, 485, 464, 0, 0, 155, 140, 256,
  0, 248, 241, 0, 255, 362, 378, 0, 255, 0, 259, 165, 148, 0, 0, 249, 242, 0, 253, 240, 164, 0,
  150, 0, 245, 257, 355, 0, 384, 259, 242, 0, 0, 247, 264, 362, 0, 379, 155, 153, 0, 0, 250, 252,
  249, 0, 245, 367, 353, 0, 0, 360, 343, 466, 0, 450, 158, 0, 140, 247, 250, 0, 0, 250, 262, 257,
  252, 0, 0, 341, 356, 255, 261, 0, 0, 147, 167, 361, 0, 367, 249, 259, 0, 0, 262, 238, 161, 0,
  168, 370, 346, 0, 0, 251, 253, 448, 0, 464, 371, 346, 0, 0, 256, 261, 259, 256, 0, 0, 357, 360,
  192, 0, 153, 264, 242, 0, 363, 376, 0, 0, 252, 272, 247, 0, 247, 158, 151, 0, 0, 257, 261]

theorem paths_eq : openPaths subDepth (top 29) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 29) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 21 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 32 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 39 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 40 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 43 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 45 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 48 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 52 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 53 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 57 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 58 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 62 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 65 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 67 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 71 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 76 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 78 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 81 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 82 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 87 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 92 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 94 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 98 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 103 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 107 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 113 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 116 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 118 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 123 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 126 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 131 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 135 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 139 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 141 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 143 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 147 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 152 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 157 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 159 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 164 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 167 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 169 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 174 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 178 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 182 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 185 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 186 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 190 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 193 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 197 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 201 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 204 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 208 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 212 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 217 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 219 := forall_lt_chunk a66 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 29) :=
  covered_of_runs (top_valid 29) paths_eq (by decide) (by decide)
    (fun i hi => a67 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part029
