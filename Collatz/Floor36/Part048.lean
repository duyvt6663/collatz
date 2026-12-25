import Collatz.Floor36.Defs

/-! Packed sieve below `2 ^ 36`: generated kernel checks, node 48 of 52 (146 runs). -/

namespace Collatz.Floor36.Part048

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor36

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 68, 20, 84, 52, 60, 124, 74, 42, 106, 26, 90, 6, 70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 62,
  126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 25, 89, 121, 37, 101, 21, 53, 117, 29, 93, 3, 67, 35,
  99, 19, 83, 51, 115, 11, 75, 43, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  244, 246, 0, 0, 147, 156, 0, 368, 369, 265, 0, 243, 246, 263, 0, 251, 0, 239, 168, 165, 0, 0,
  263, 255, 361, 0, 372, 256, 243, 0, 0, 259, 244, 163, 0, 168, 170, 0, 156, 247, 244, 0, 0, 345,
  346, 245, 0, 249, 372, 370, 0, 0, 469, 459, 351, 0, 364, 259, 254, 0, 0, 351, 361, 254, 0, 257,
  246, 238, 0, 0, 162, 183, 246, 0, 260, 359, 369, 0, 0, 246, 252, 464, 0, 469, 349, 385, 0, 0,
  246, 248, 150, 0, 148, 250, 244, 0, 0, 349, 359, 151, 0, 154, 251, 251, 0, 231, 244, 0, 0, 381,
  361, 243, 268, 0, 183, 149, 0, 0, 254, 239, 249, 0, 242, 0, 252, 245, 371, 0, 355, 0, 246, 243,
  157, 0, 159, 164, 0, 151, 255, 261, 0, 0, 389, 361, 245, 0, 246, 351, 382, 0, 0, 462, 453, 341,
  0, 355, 252, 275, 0, 0, 411, 360, 235, 0, 247, 237, 246, 0, 0, 148, 153, 246, 0, 260, 362, 371,
  0, 0, 239, 258, 459, 0, 437, 361, 365, 0, 0, 377, 358, 449, 0, 503, 576, 568, 0, 0, 468, 463,
  257, 0, 240, 0, 240, 245, 350, 0, 354, 462, 479, 0, 0, 358, 360, 256, 0, 261, 352, 359, 0]

theorem paths_eq : openPaths subDepth (top 48) = paths := by decide +kernel

theorem paths_len : paths.length = 73 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 48) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 7 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 23 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 26 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 33 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 39 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 43 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 45 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 48 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 52 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 67 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 72 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 75 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 79 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 83 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 84 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 88 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 93 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 97 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 99 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 103 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 109 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 111 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 115 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 120 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 125 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 128 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 131 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 137 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 142 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 144 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 147 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 151 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 152 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 155 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 157 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 161 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 164 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 169 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 173 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 175 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 179 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 182 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 184 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 188 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 189 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 191 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 192 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 193 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 196 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 197 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 200 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 204 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 207 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 208 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 211 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 213 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 216 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 219 := forall_lt_chunk a67 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 48) :=
  covered_of_runs (top_valid 48) paths_eq (by decide) (by decide)
    (fun i hi => a68 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor36.Part048
