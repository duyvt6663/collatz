import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 208 of 530 (188 runs). -/

namespace Collatz.Floor40.Part208

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  96, 16, 48, 112, 8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 12, 76, 44, 108, 28,
  92, 60, 124, 10, 74, 42, 122, 38, 102, 22, 86, 54, 14, 78, 110, 1, 65, 33, 9, 73, 41, 105, 25,
  89, 121, 5, 69, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 11, 75, 43, 107, 27, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  206, 0, 194, 201, 209, 0, 202, 0, 231, 319, 305, 0, 0, 208, 211, 334, 0, 312, 0, 211, 227, 208,
  0, 214, 314, 304, 0, 0, 306, 307, 439, 0, 407, 206, 202, 0, 0, 314, 312, 306, 0, 335, 404, 406,
  0, 210, 0, 213, 330, 325, 0, 0, 209, 201, 308, 0, 314, 207, 205, 0, 0, 416, 412, 300, 0, 300,
  312, 299, 0, 0, 399, 397, 498, 0, 519, 419, 399, 0, 322, 291, 0, 0, 212, 222, 208, 0, 198, 0,
  201, 202, 0, 315, 308, 210, 0, 229, 298, 295, 0, 0, 418, 431, 312, 0, 307, 0, 200, 228, 306, 0,
  314, 0, 205, 214, 312, 315, 0, 0, 230, 217, 227, 0, 207, 420, 0, 435, 302, 319, 0, 0, 225, 204,
  314, 0, 325, 207, 202, 0, 0, 297, 305, 198, 198, 0, 0, 213, 201, 310, 0, 298, 0, 220, 212, 214,
  0, 214, 303, 333, 0, 0, 310, 321, 428, 0, 441, 429, 433, 0, 0, 487, 494, 313, 0, 311, 398, 404,
  0, 0, 323, 320, 211, 0, 219, 400, 403, 0, 0, 310, 305, 508, 0, 506, 407, 421, 0, 0, 417, 412,
  300, 0, 307, 211, 208, 0, 0, 312, 307, 302, 0, 321, 431, 400, 0, 0, 293, 308, 223, 0, 208, 408,
  411, 0, 0, 317, 310, 208, 0, 202, 0, 210, 200, 307, 0, 321, 320, 323, 0, 0, 409, 418, 493, 0,
  519, 410, 411, 0, 0, 419, 411, 291, 0, 313, 218, 201, 0, 0, 305, 314, 413, 0, 402, 523, 524, 0,
  0, 515, 501, 625, 0, 592, 318, 310, 0, 0, 426, 426, 520, 0, 552, 417, 402, 0]

theorem paths_eq : openPaths subDepth (top 208) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 208) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 25 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 29 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 71 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 72 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 135 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 140 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 145 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 149 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 153 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 157 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 161 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 164 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 165 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 166 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 169 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 170 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 171 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 174 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 179 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 183 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 184 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 188 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 189 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 191 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 192 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 193 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 196 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 197 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 200 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 205 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 207 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 210 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 211 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 215 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 219 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 220 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 224 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 229 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 233 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 235 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 239 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 240 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 242 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 243 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 244 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 247 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 248 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 251 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 256 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 258 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 260 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 261 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 262 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 265 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 266 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 267 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 269 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 270 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 274 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 280 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 208) :=
  covered_of_runs (top_valid 208) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part208
