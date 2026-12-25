import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 465 of 530 (188 runs). -/

namespace Collatz.Floor40.Part465

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 8, 72, 40, 104, 24, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28,
  92, 60, 124, 42, 90, 58, 122, 6, 70, 102, 22, 86, 30, 62, 126, 81, 49, 113, 9, 73, 41, 25, 89,
  57, 121, 5, 69, 37, 101, 21, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  203, 0, 210, 309, 304, 0, 0, 205, 197, 224, 0, 215, 307, 288, 0, 0, 208, 220, 417, 0, 431, 313,
  314, 0, 0, 201, 212, 207, 209, 0, 0, 313, 309, 213, 0, 207, 0, 191, 198, 332, 0, 317, 421, 396,
  0, 0, 315, 320, 204, 0, 226, 299, 312, 0, 0, 407, 419, 296, 0, 305, 418, 409, 0, 0, 523, 501,
  304, 0, 302, 416, 413, 0, 0, 298, 310, 216, 0, 203, 0, 215, 208, 0, 214, 223, 314, 0, 316, 203,
  201, 0, 0, 418, 451, 303, 0, 312, 0, 326, 301, 204, 0, 227, 298, 311, 0, 0, 195, 202, 225, 210,
  0, 0, 325, 327, 0, 218, 210, 305, 0, 296, 209, 200, 0, 0, 303, 326, 219, 0, 203, 218, 215, 0,
  309, 0, 308, 196, 214, 0, 0, 423, 440, 296, 0, 309, 325, 310, 0, 0, 204, 197, 411, 0, 402, 300,
  307, 0, 0, 200, 203, 222, 211, 0, 0, 293, 315, 210, 0, 196, 328, 312, 0, 0, 354, 310, 411, 0,
  402, 424, 400, 0, 0, 320, 316, 417, 0, 425, 519, 534, 0, 0, 293, 312, 225, 0, 205, 410, 399, 0,
  0, 310, 294, 330, 0, 306, 432, 401, 0, 0, 530, 504, 426, 0, 429, 0, 216, 226, 302, 0, 326, 208,
  204, 0, 0, 307, 294, 419, 0, 411, 310, 301, 0, 0, 218, 207, 329, 0, 348, 405, 408, 0, 0, 341,
  304, 210, 0, 209, 414, 406, 0, 0, 518, 504, 304, 0, 344, 398, 401, 0, 0, 403, 409, 299, 0, 314,
  413, 407, 0, 0, 488, 504, 584, 0, 611, 500, 494, 0, 0, 411, 400, 522, 0, 502]

theorem paths_eq : openPaths subDepth (top 465) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 465) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 37 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 41 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 51 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 55 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 66 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 69 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 79 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 83 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 86 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 91 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 95 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 98 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 106 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 117 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 125 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 129 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 134 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 139 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 140 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 143 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 145 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 150 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 152 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 154 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 159 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 164 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 168 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 172 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 174 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 176 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 177 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 178 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 182 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 185 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 186 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 187 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 190 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 192 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 195 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 196 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 200 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 203 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 205 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 208 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 209 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 210 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 212 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 215 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 218 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 223 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 225 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 227 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 229 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 234 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 237 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 238 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 242 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 246 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 247 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 250 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 251 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 252 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 255 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 259 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 260 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 263 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 265 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 268 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 269 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 270 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 272 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 273 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 274 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 277 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 278 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 279 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 281 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 465) :=
  covered_of_runs (top_valid 465) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part465
