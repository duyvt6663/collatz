import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 129 of 530 (188 runs). -/

namespace Collatz.Floor40.Part129

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 80, 48, 112, 24, 88, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28,
  92, 60, 2, 66, 34, 98, 18, 82, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 33, 97, 81, 69, 37, 101, 13, 45, 109, 61, 125, 3, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 27, 91, 59, 123, 7, 71, 103, 55, 15, 79, 47, 111, 31, 95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  205, 0, 205, 310, 309, 0, 0, 309, 310, 432, 0, 400, 0, 210, 225, 336, 0, 308, 197, 212, 0, 212,
  0, 207, 313, 322, 0, 201, 0, 214, 307, 297, 0, 0, 409, 424, 521, 0, 521, 411, 433, 0, 0, 412,
  409, 296, 0, 309, 226, 213, 0, 0, 292, 300, 310, 0, 307, 406, 409, 0, 0, 300, 300, 228, 0, 209,
  334, 304, 0, 0, 218, 212, 231, 0, 229, 0, 427, 399, 301, 0, 322, 219, 203, 0, 0, 322, 309, 209,
  0, 213, 315, 309, 0, 207, 0, 217, 314, 322, 0, 0, 424, 409, 323, 0, 309, 218, 209, 0, 0, 406,
  404, 503, 0, 523, 326, 325, 0, 0, 409, 415, 509, 0, 503, 608, 604, 0, 0, 518, 512, 419, 0, 410,
  503, 544, 0, 0, 419, 419, 412, 0, 443, 315, 315, 0, 0, 219, 196, 304, 0, 295, 313, 311, 0, 0,
  406, 414, 414, 0, 418, 322, 291, 0, 0, 426, 429, 501, 0, 494, 212, 210, 0, 204, 0, 194, 313, 297,
  0, 197, 0, 210, 226, 0, 207, 335, 334, 0, 0, 216, 207, 305, 308, 0, 401, 0, 408, 302, 315, 0,
  212, 201, 0, 0, 314, 303, 410, 0, 403, 298, 308, 0, 0, 217, 207, 297, 0, 317, 537, 509, 0, 0,
  415, 449, 433, 0, 411, 320, 317, 0, 0, 332, 305, 208, 0, 206, 215, 201, 0, 296, 0, 306, 202, 209,
  0, 0, 412, 416, 306, 0, 331, 210, 205, 0, 0, 302, 305, 195, 217, 0, 200, 209, 0, 317, 0, 319,
  408, 412, 0, 0, 324, 305, 206, 0, 212, 304, 323, 0, 0, 221, 217, 211, 0, 195]

theorem paths_eq : openPaths subDepth (top 129) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 129) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 58 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 62 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 70 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 87 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 91 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 101 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 104 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 110 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 111 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 113 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 114 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 118 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 119 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 120 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 122 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 123 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 124 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 127 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 128 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 129 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 131 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 132 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 133 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 136 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 137 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 138 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 140 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 142 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 147 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 150 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 154 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 155 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 156 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 158 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 160 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 164 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 165 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 174 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 177 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 182 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 184 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 189 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 196 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 202 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 204 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 206 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 208 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 213 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 216 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 217 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 220 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 221 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 222 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 224 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 226 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 230 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 234 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 239 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 244 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 245 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 248 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 255 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 259 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 263 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 265 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 269 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 273 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 281 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 129) :=
  covered_of_runs (top_valid 129) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part129
