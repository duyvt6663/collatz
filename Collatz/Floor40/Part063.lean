import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 63 of 530 (184 runs). -/

namespace Collatz.Floor40.Part063

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  20, 52, 116, 12, 76, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26,
  90, 122, 6, 22, 86, 54, 14, 46, 110, 30, 94, 62, 126, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67,
  35, 99, 19, 83, 51, 115, 11, 43, 107, 27, 91, 59, 123, 71, 39, 103, 15, 79, 47, 111, 31, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  207, 0, 222, 0, 202, 205, 307, 0, 319, 212, 198, 0, 0, 314, 297, 220, 212, 0, 0, 208, 201, 315,
  0, 306, 294, 314, 0, 0, 424, 429, 408, 0, 443, 328, 315, 0, 0, 433, 404, 497, 0, 537, 308, 291,
  0, 0, 410, 400, 291, 0, 310, 224, 236, 0, 0, 414, 404, 307, 0, 305, 208, 223, 0, 0, 305, 338,
  203, 0, 201, 308, 298, 0, 218, 0, 206, 196, 202, 0, 0, 310, 351, 223, 0, 219, 208, 213, 0, 209,
  0, 213, 0, 216, 195, 305, 0, 310, 436, 406, 0, 0, 321, 308, 205, 0, 216, 315, 317, 0, 219, 0,
  208, 311, 346, 0, 0, 200, 208, 338, 0, 327, 420, 409, 0, 0, 305, 315, 205, 0, 210, 318, 309, 0,
  0, 418, 420, 513, 0, 524, 408, 429, 0, 0, 416, 419, 312, 0, 318, 216, 210, 0, 0, 307, 299, 413,
  0, 392, 317, 316, 0, 0, 406, 431, 491, 0, 508, 624, 595, 0, 0, 512, 507, 419, 0, 427, 522, 510,
  0, 0, 425, 445, 497, 0, 509, 294, 331, 0, 0, 419, 406, 305, 0, 296, 207, 209, 0, 0, 416, 411,
  310, 0, 311, 209, 201, 0, 0, 310, 313, 319, 0, 311, 437, 405, 0, 0, 425, 415, 313, 0, 306, 404,
  404, 0, 0, 489, 502, 212, 0, 200, 0, 200, 206, 324, 0, 314, 440, 413, 0, 0, 315, 302, 219, 0,
  215, 284, 299, 0, 210, 0, 214, 323, 308, 0, 0, 214, 205, 315, 324, 0, 0, 209, 209, 420, 0, 442,
  316, 308, 0, 0, 206, 199, 218, 207, 0, 0, 308, 306]

theorem paths_eq : openPaths subDepth (top 63) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 63) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 32 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 46 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 70 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 93 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 105 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 117 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 121 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 129 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 133 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 134 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 135 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 137 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 138 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 139 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 142 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 143 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 146 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 151 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 153 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 155 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 157 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 161 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 162 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 164 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 165 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 166 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 169 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 170 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 171 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 173 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 174 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 175 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 178 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 179 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 180 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 182 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 183 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 187 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 188 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 196 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 197 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 205 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 207 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 210 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 211 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 215 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 218 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 220 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 223 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 224 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 227 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 231 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 234 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 235 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 239 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 243 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 248 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 255 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 261 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 263 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 265 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 270 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 63) :=
  covered_of_runs (top_valid 63) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part063
