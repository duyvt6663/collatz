import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 4 of 52 (146 runs). -/

namespace Collatz.Floor36.Part004

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 24, 88, 56, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44,
  108, 28, 60, 124, 2, 66, 34, 50, 114, 42, 106, 6, 38, 102, 22, 86, 14, 78, 46, 110, 30, 94, 62,
  126, 65, 33, 97, 17, 81, 9, 73, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 27, 91, 59, 39, 103, 87,
  55, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  254, 252, 0, 0, 387, 358, 353, 0, 352, 452, 454, 0, 0, 150, 156, 241, 0, 255, 374, 344, 0, 0,
  248, 248, 253, 0, 254, 146, 151, 0, 362, 341, 0, 0, 241, 247, 251, 0, 249, 0, 474, 468, 563, 0,
  562, 357, 355, 0, 0, 454, 449, 370, 0, 362, 263, 239, 0, 0, 456, 466, 352, 0, 358, 350, 367, 0,
  0, 239, 249, 464, 0, 499, 359, 358, 0, 0, 274, 273, 251, 269, 0, 0, 344, 359, 348, 0, 362, 247,
  247, 0, 0, 241, 240, 157, 0, 158, 252, 278, 0, 250, 260, 0, 0, 156, 156, 245, 254, 0, 264, 0,
  242, 354, 370, 0, 0, 142, 153, 256, 0, 266, 363, 0, 363, 249, 239, 0, 0, 456, 457, 360, 0, 375,
  235, 260, 0, 0, 160, 187, 253, 0, 270, 390, 359, 0, 258, 0, 247, 374, 368, 0, 0, 252, 244, 252,
  0, 255, 155, 164, 0, 150, 161, 0, 0, 237, 254, 256, 250, 0, 0, 345, 363, 359, 0, 381, 450, 483,
  0, 0, 152, 158, 268, 0, 243, 350, 364, 0, 0, 265, 245, 249, 0, 252, 162, 150, 0, 363, 374, 0, 0,
  238, 235, 259, 0, 238, 246, 292, 0, 0, 158, 151, 254, 255, 0, 0, 364, 364, 250, 0, 267]

theorem paths_eq : openPaths subDepth (top 4) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 4) paths groups i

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
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 42 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 44 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 45 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 49 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 60 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 63 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 67 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 69 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 71 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 72 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 76 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 79 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 83 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 86 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 88 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 93 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 97 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 103 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 106 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 111 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 115 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 124 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 128 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 129 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 132 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 141 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 144 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 147 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 151 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 155 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 160 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 165 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 169 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 171 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 174 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 180 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 183 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 187 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 191 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 195 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 199 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 203 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 208 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 211 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 215 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 218 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 219 := forall_lt_chunk a67 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 4) :=
  covered_of_runs (top_valid 4) paths_eq (by decide) (by decide)
    (fun i hi => a68 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part004
