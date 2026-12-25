import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 190 of 530 (188 runs). -/

namespace Collatz.Floor40.Part190

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 92, 60, 124, 2, 66, 98, 10, 74, 42, 106, 26, 90, 58, 6, 70, 38, 22, 86, 54, 118,
  14, 78, 46, 110, 30, 94, 62, 126, 33, 81, 49, 113, 9, 73, 41, 25, 89, 57, 121, 5, 69, 37, 101,
  21, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 11, 75, 107, 59, 39, 103, 23, 87, 119, 15, 79, 47]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  506, 498, 0, 0, 407, 448, 502, 0, 409, 310, 308, 0, 0, 511, 519, 411, 0, 393, 589, 588, 0, 0,
  499, 513, 416, 0, 402, 328, 292, 0, 0, 416, 405, 490, 0, 501, 297, 311, 0, 0, 437, 414, 310, 0,
  321, 211, 201, 0, 0, 414, 418, 516, 0, 545, 306, 292, 0, 0, 420, 410, 318, 0, 298, 200, 205, 0,
  0, 408, 446, 319, 0, 308, 208, 202, 0, 0, 311, 308, 317, 0, 322, 413, 420, 0, 221, 0, 209, 291,
  300, 0, 0, 208, 205, 209, 0, 221, 338, 316, 0, 217, 0, 210, 0, 307, 316, 402, 0, 406, 330, 306,
  0, 0, 202, 225, 321, 0, 304, 202, 198, 0, 0, 221, 212, 320, 325, 0, 0, 203, 216, 198, 0, 193, 0,
  310, 309, 205, 0, 206, 426, 421, 0, 0, 303, 312, 522, 0, 521, 408, 433, 0, 0, 396, 422, 299, 0,
  335, 207, 217, 0, 0, 319, 305, 320, 0, 327, 432, 403, 0, 207, 205, 0, 198, 206, 0, 0, 305, 299,
  207, 0, 207, 298, 315, 0, 0, 207, 206, 198, 0, 205, 0, 305, 318, 221, 0, 207, 400, 428, 0, 0,
  307, 303, 300, 0, 318, 204, 209, 0, 0, 436, 434, 296, 0, 312, 206, 214, 0, 202, 0, 218, 303, 329,
  0, 0, 212, 208, 310, 0, 314, 317, 335, 0, 0, 411, 425, 412, 0, 409, 323, 299, 0, 0, 402, 422,
  539, 0, 513, 202, 0, 202, 295, 330, 0, 195, 0, 202, 202, 0, 213, 208, 198, 0, 0, 296, 303, 403,
  0, 403, 300, 308, 0, 315, 0, 308, 320, 316, 0, 0, 216, 218, 218, 0, 207]

theorem paths_eq : openPaths subDepth (top 190) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 190) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 10 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 13 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 14 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 15 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 17 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 18 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 19 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 22 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 23 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 24 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 26 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 28 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 32 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 33 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 35 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 37 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 41 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 44 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 49 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 50 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 51 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 53 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 54 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 58 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 59 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 62 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 67 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 68 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 71 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 76 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 78 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 81 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 82 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 86 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 91 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 95 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 97 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 103 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 105 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 107 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 109 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 114 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 117 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 122 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 124 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 129 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 134 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 138 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 139 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 143 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 144 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 146 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 147 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 148 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 151 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 152 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 155 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 160 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 162 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 165 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 177 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 181 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 186 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 195 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 216 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 220 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 225 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 228 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 232 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 233 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 234 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 236 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 238 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 242 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 243 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 245 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 248 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 255 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 264 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 268 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 274 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 190) :=
  covered_of_runs (top_valid 190) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part190
