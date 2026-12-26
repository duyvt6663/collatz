import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 21 of 530 (188 runs). -/

namespace Collatz.Floor40.Part021

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  72, 40, 104, 24, 4, 68, 84, 52, 116, 12, 44, 108, 2, 66, 34, 98, 18, 82, 114, 10, 74, 42, 106,
  26, 90, 58, 122, 6, 38, 102, 22, 86, 54, 118, 14, 78, 46, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 31, 95,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 224, 214, 313, 0, 307, 206, 197, 0, 0, 212, 212, 227, 0, 221, 294, 314, 0, 0, 332, 309, 297,
  0, 317, 430, 404, 0, 0, 221, 230, 210, 206, 0, 0, 300, 328, 418, 470, 0, 0, 300, 324, 202, 0,
  233, 304, 297, 0, 0, 225, 206, 310, 0, 296, 0, 197, 206, 309, 0, 305, 429, 396, 0, 0, 296, 319,
  206, 0, 203, 425, 435, 0, 0, 518, 501, 311, 0, 317, 405, 396, 0, 0, 200, 220, 203, 216, 0, 0,
  321, 307, 412, 0, 421, 308, 328, 0, 0, 229, 215, 316, 0, 309, 303, 305, 0, 0, 203, 205, 224, 0,
  219, 0, 212, 205, 328, 0, 300, 427, 413, 0, 0, 492, 549, 428, 0, 450, 429, 424, 0, 0, 320, 303,
  206, 0, 203, 297, 320, 0, 0, 307, 297, 417, 0, 464, 303, 290, 0, 0, 201, 208, 305, 0, 308, 208,
  209, 0, 0, 209, 217, 407, 430, 0, 0, 495, 526, 297, 0, 312, 409, 466, 0, 0, 294, 298, 221, 0,
  213, 415, 435, 0, 0, 299, 315, 599, 0, 611, 505, 492, 0, 0, 418, 421, 506, 0, 504, 400, 425, 0,
  0, 514, 497, 312, 0, 324, 417, 404, 0, 0, 221, 223, 212, 206, 0, 0, 339, 303, 443, 0, 423, 319,
  311, 0, 0, 204, 205, 322, 0, 293, 434, 439, 0, 0, 309, 295, 419, 0, 427, 495, 495, 0, 0, 303,
  292, 395, 0, 404, 317, 296, 0, 0, 219, 209, 315, 0, 334, 209, 199, 0, 0, 408, 412, 335, 0, 300,
  228, 218, 0, 206, 0, 214, 332, 310, 0, 299, 0, 332, 224, 211, 0, 0, 201, 201]

theorem paths_eq : openPaths subDepth (top 21) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 21) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 37 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 61 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 69 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 73 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 90 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 123 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 125 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 126 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 127 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 131 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 135 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 139 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 141 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 143 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 145 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 150 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 153 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 158 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 160 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 163 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 164 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 165 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 168 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 169 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 173 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 177 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 178 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 182 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 183 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 185 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 186 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 187 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 190 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 191 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 192 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 194 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 195 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 196 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 199 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 201 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 204 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 205 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 209 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 216 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 218 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 220 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 225 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 228 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 229 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 233 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 237 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 238 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 245 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 247 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 252 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 255 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 259 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 263 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 267 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 271 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 275 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 280 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 21) :=
  covered_of_runs (top_valid 21) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part021
