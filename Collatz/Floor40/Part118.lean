import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 118 of 530 (188 runs). -/

namespace Collatz.Floor40.Part118

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 96, 16, 80, 48, 112, 8, 40, 104, 88, 4, 68, 36, 100, 20, 84, 52, 116, 76, 44, 108, 28, 92,
  60, 124, 2, 66, 34, 114, 6, 70, 102, 14, 78, 46, 30, 94, 1, 65, 33, 97, 17, 81, 113, 25, 57, 121,
  5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 93, 61, 125, 3, 67, 35, 99, 19, 51, 115, 11,
  75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  218, 0, 207, 323, 323, 0, 208, 0, 197, 205, 197, 0, 0, 293, 321, 324, 0, 301, 420, 413, 0, 0,
  217, 213, 206, 203, 0, 0, 300, 319, 212, 213, 0, 303, 302, 0, 0, 213, 226, 454, 0, 417, 332, 324,
  0, 0, 312, 305, 418, 0, 423, 499, 530, 0, 0, 417, 407, 199, 201, 0, 0, 303, 313, 199, 0, 205,
  306, 302, 0, 0, 406, 407, 306, 0, 302, 220, 211, 0, 0, 322, 294, 206, 0, 215, 212, 201, 0, 199,
  0, 200, 207, 0, 200, 306, 339, 0, 201, 0, 218, 0, 312, 336, 402, 0, 413, 306, 309, 0, 294, 0,
  321, 198, 215, 0, 414, 426, 0, 0, 301, 305, 214, 0, 208, 304, 337, 0, 0, 197, 209, 311, 0, 316,
  0, 193, 217, 207, 202, 0, 208, 0, 206, 303, 307, 0, 0, 395, 417, 531, 0, 497, 327, 312, 0, 0,
  426, 416, 318, 0, 327, 224, 211, 0, 0, 405, 428, 336, 0, 321, 199, 202, 0, 0, 325, 307, 314, 0,
  306, 417, 392, 0, 207, 0, 222, 325, 353, 0, 0, 217, 205, 303, 0, 301, 209, 203, 0, 0, 410, 419,
  312, 0, 306, 204, 216, 0, 207, 0, 211, 312, 293, 0, 0, 216, 204, 314, 0, 303, 294, 317, 0, 0,
  422, 405, 477, 0, 399, 297, 319, 0, 0, 423, 409, 525, 0, 510, 417, 424, 0, 0, 493, 512, 505, 0,
  500, 635, 591, 0, 0, 312, 304, 443, 0, 408, 532, 495, 0, 0, 412, 420, 430, 0, 406, 302, 305, 0,
  0, 205, 220, 301, 0, 302, 503, 517, 0, 0, 419, 411, 404, 0, 405, 313, 319, 0]

theorem paths_eq : openPaths subDepth (top 118) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 118) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 52 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 56 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 58 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 62 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 70 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 100 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 131 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 140 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 142 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 146 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 147 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 149 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 150 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 154 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 155 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 158 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 163 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 164 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 167 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 172 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 174 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 177 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 178 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 182 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 184 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 189 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 192 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 196 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 197 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 200 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 204 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 208 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 213 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 216 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 220 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 221 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 222 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 224 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 226 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 230 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 231 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 233 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 234 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 235 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 238 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 239 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 240 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 242 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 243 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 244 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 247 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 249 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 251 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 252 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 253 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 256 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 257 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 258 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 260 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 262 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 267 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 270 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 271 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 274 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 278 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 280 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 118) :=
  covered_of_runs (top_valid 118) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part118
