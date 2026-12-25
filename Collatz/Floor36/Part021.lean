import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 21 of 52 (146 runs). -/

namespace Collatz.Floor36.Part021

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 12, 76, 28, 92, 124, 34, 98, 18, 50,
  114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 118, 14, 78, 46, 110, 30, 94, 62,
  126, 1, 65, 17, 81, 49, 37, 101, 21, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 35, 99, 43, 107,
  27, 59, 123]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 246, 253, 351, 0, 341, 0, 240, 271, 0, 252, 258, 166, 0, 154, 460, 471, 0, 0, 367, 374, 258,
  0, 258, 376, 356, 0, 0, 252, 243, 351, 0, 364, 148, 158, 0, 0, 248, 248, 265, 0, 236, 148, 176,
  0, 0, 156, 156, 286, 0, 244, 264, 0, 247, 349, 345, 0, 235, 0, 280, 159, 0, 149, 248, 253, 0, 0,
  249, 261, 254, 249, 0, 0, 365, 360, 416, 0, 365, 248, 275, 0, 0, 235, 233, 165, 0, 160, 391, 365,
  0, 0, 246, 250, 448, 0, 468, 375, 347, 0, 0, 443, 461, 361, 0, 346, 255, 251, 0, 0, 360, 381,
  258, 0, 244, 359, 353, 0, 250, 0, 254, 468, 464, 0, 0, 354, 346, 250, 0, 242, 373, 376, 0, 0,
  557, 548, 456, 0, 473, 450, 462, 0, 0, 364, 355, 250, 0, 256, 151, 157, 0, 351, 360, 0, 0, 261,
  241, 248, 0, 275, 167, 0, 167, 258, 250, 0, 0, 249, 237, 255, 252, 0, 0, 373, 374, 359, 0, 355,
  241, 248, 0, 0, 256, 244, 147, 0, 160, 370, 344, 0, 0, 269, 246, 441, 0, 450, 369, 351, 0, 263,
  252, 0, 0, 149, 157, 155, 0, 150, 239, 249, 0, 0, 243, 248, 243, 261, 0, 0, 351, 367]

theorem paths_eq : openPaths subDepth (top 21) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 21) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 21 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 24 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 30 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 33 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 42 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 55 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 59 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 68 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 95 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 96 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 100 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 101 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 117 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 121 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 124 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 126 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 129 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 133 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 134 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 135 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 138 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 139 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 142 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 144 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 148 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 151 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 155 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 163 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 168 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 172 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 174 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 177 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 182 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 186 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 190 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 192 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 194 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 195 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 198 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 203 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 208 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 213 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 217 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 219 := forall_lt_chunk a69 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 21) :=
  covered_of_runs (top_valid 21) paths_eq (by decide) (by decide)
    (fun i hi => a70 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part021
