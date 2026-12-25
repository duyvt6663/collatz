import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 5 of 530 (184 runs). -/

namespace Collatz.Floor40.Part005

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 80, 48, 8, 40, 104, 24, 88, 56, 120, 34, 82, 50, 114, 10, 74, 42, 26, 90, 58, 122, 6, 70, 38,
  102, 22, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 93, 61, 125, 3, 67, 99,
  11, 75, 43, 107, 27, 91, 59, 7, 71, 39, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 316, 318, 218, 0, 218, 221, 216, 0, 204, 0, 217, 0, 204, 220, 304, 0, 307, 410, 407, 0, 0,
  298, 301, 204, 0, 214, 315, 304, 0, 0, 219, 206, 0, 207, 206, 303, 0, 324, 211, 213, 0, 0, 317,
  331, 209, 0, 208, 207, 216, 0, 319, 0, 314, 196, 201, 0, 0, 441, 420, 292, 0, 333, 306, 312, 0,
  0, 248, 205, 413, 0, 415, 312, 335, 0, 0, 215, 208, 206, 232, 0, 0, 308, 296, 221, 0, 206, 307,
  308, 0, 0, 316, 290, 408, 0, 406, 400, 445, 0, 0, 308, 313, 415, 0, 416, 498, 502, 0, 0, 508,
  503, 406, 0, 404, 418, 413, 0, 0, 328, 309, 519, 0, 510, 406, 430, 0, 0, 607, 593, 519, 0, 553,
  428, 485, 0, 0, 315, 315, 398, 0, 416, 510, 517, 0, 0, 315, 308, 396, 0, 414, 315, 305, 0, 0,
  198, 212, 430, 0, 425, 508, 488, 0, 0, 300, 332, 444, 0, 427, 307, 298, 0, 0, 210, 213, 440, 0,
  440, 305, 309, 0, 0, 211, 220, 307, 0, 334, 315, 304, 0, 0, 405, 411, 203, 205, 0, 0, 305, 312,
  218, 0, 192, 224, 204, 0, 0, 297, 299, 204, 218, 0, 305, 0, 312, 410, 406, 0, 0, 320, 327, 220,
  0, 242, 306, 299, 0, 0, 201, 206, 195, 0, 219, 0, 309, 345, 199, 0, 209, 206, 229, 0, 303, 0,
  306, 213, 198, 0, 0, 451, 451, 314, 0, 300, 496, 514, 0, 0, 411, 417, 417, 0, 412, 319, 318, 0,
  0, 202, 209, 306, 0, 301, 318, 291, 0, 0, 411, 432]

theorem paths_eq : openPaths subDepth (top 5) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 5) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 58 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 78 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 83 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 87 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 91 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 93 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 95 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 96 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 97 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 101 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 104 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 111 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 113 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 114 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 115 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 119 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 120 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 122 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 123 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 124 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 127 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 128 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 129 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 131 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 132 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 133 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 137 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 140 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 141 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 142 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 145 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 147 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 149 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 151 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 156 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 158 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 159 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 160 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 164 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 167 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 169 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 174 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 176 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 178 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 183 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 186 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 190 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 193 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 197 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 201 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 206 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 210 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 213 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 218 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 222 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 226 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 230 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 233 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 237 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 242 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 247 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 248 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 251 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 253 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 256 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 257 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 258 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 260 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 262 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 267 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 270 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 274 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 5) :=
  covered_of_runs (top_valid 5) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part005
