import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 257 of 530 (188 runs). -/

namespace Collatz.Floor40.Part257

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 106, 26, 90, 58, 122, 6,
  70, 38, 14, 78, 46, 110, 30, 94, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 89, 57,
  121, 101, 21, 53, 117, 13, 77, 109, 29, 93, 61, 125, 19, 83, 115, 43, 107, 27, 91, 59, 15, 79,
  47, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  298, 0, 317, 211, 214, 0, 0, 193, 218, 295, 311, 0, 0, 227, 206, 417, 0, 404, 320, 305, 0, 0,
  489, 506, 436, 0, 413, 413, 420, 0, 0, 314, 316, 226, 0, 204, 327, 296, 0, 0, 335, 295, 441, 0,
  408, 411, 393, 0, 0, 532, 503, 320, 0, 308, 443, 392, 0, 0, 416, 407, 504, 0, 498, 504, 512, 0,
  0, 602, 603, 301, 0, 306, 438, 416, 0, 0, 504, 492, 424, 0, 412, 404, 409, 0, 0, 322, 300, 208,
  0, 206, 310, 310, 0, 0, 319, 336, 414, 0, 427, 329, 306, 0, 0, 213, 197, 436, 0, 418, 500, 506,
  0, 0, 314, 314, 427, 0, 425, 205, 204, 0, 0, 303, 320, 202, 224, 0, 0, 215, 205, 316, 0, 317,
  299, 304, 0, 0, 402, 394, 313, 0, 317, 209, 205, 0, 0, 206, 207, 0, 415, 406, 329, 0, 317, 211,
  206, 0, 0, 319, 309, 212, 0, 226, 293, 353, 0, 198, 0, 212, 409, 405, 0, 0, 510, 503, 325, 0,
  313, 405, 409, 0, 0, 322, 316, 203, 0, 202, 435, 413, 0, 0, 306, 300, 212, 0, 211, 321, 311, 0,
  0, 307, 309, 436, 0, 404, 0, 207, 198, 317, 0, 304, 209, 216, 0, 0, 200, 205, 204, 0, 212, 0,
  214, 222, 327, 0, 334, 208, 204, 0, 0, 300, 304, 220, 272, 0, 0, 211, 203, 295, 0, 304, 325, 298,
  0, 0, 403, 430, 196, 221, 0, 0, 317, 321, 207, 211, 0, 309, 319, 0, 0, 194, 213, 326, 0, 312,
  411, 401, 0, 0, 305, 316, 319, 0, 306, 201, 208, 0, 0, 212, 205, 198, 214, 0]

theorem paths_eq : openPaths subDepth (top 257) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 257) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 24 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 26 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 27 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 28 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 32 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 36 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 46 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 49 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 50 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 51 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 54 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 55 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 58 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 59 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 60 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 62 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 63 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 64 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 67 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 68 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 69 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 72 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 73 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 76 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 77 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 78 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 80 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 81 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 82 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 86 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 90 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 94 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 96 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 98 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 100 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 105 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 107 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 108 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 109 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 112 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 114 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 116 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 118 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 122 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 127 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 131 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 133 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 137 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 140 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 145 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 148 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 149 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 152 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 157 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 159 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 163 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 168 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 169 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 172 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 173 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 174 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 177 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 178 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 182 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 186 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 187 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 191 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 195 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 199 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 201 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 203 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 206 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 209 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 214 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 218 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 222 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 225 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 230 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 235 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 239 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 241 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 245 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 247 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 251 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 255 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 259 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 263 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 265 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 269 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 272 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 277 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 280 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 282 := forall_lt_chunk a103 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 257) :=
  covered_of_runs (top_valid 257) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part257
