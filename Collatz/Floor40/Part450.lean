import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 450 of 530 (188 runs). -/

namespace Collatz.Floor40.Part450

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 76,
  28, 92, 124, 2, 66, 34, 18, 82, 90, 58, 122, 102, 22, 54, 118, 1, 65, 33, 97, 81, 49, 113, 9, 73,
  41, 105, 25, 89, 57, 121, 5, 69, 101, 21, 85, 53, 117, 13, 45, 109, 3, 67, 35, 99, 19, 83, 51,
  115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 194, 207, 297, 0, 327, 206, 226, 0, 0, 319, 309, 416, 0, 430, 322, 311, 0, 0, 211, 226, 330,
  0, 300, 409, 416, 0, 0, 522, 503, 415, 0, 410, 416, 428, 0, 0, 319, 302, 220, 0, 215, 316, 315,
  0, 0, 215, 203, 323, 0, 313, 308, 309, 0, 0, 407, 434, 210, 206, 0, 0, 299, 301, 196, 0, 215, 0,
  201, 202, 0, 207, 212, 296, 0, 299, 0, 209, 213, 308, 0, 305, 419, 410, 0, 0, 311, 314, 295, 322,
  0, 0, 201, 212, 215, 201, 0, 0, 347, 306, 205, 0, 207, 218, 210, 0, 0, 225, 208, 205, 209, 0, 0,
  304, 321, 0, 219, 199, 299, 0, 313, 315, 309, 0, 0, 408, 436, 220, 205, 0, 0, 317, 305, 217, 0,
  199, 322, 301, 0, 0, 220, 211, 400, 0, 413, 306, 310, 0, 0, 297, 317, 416, 0, 412, 501, 491, 0,
  0, 409, 426, 195, 0, 204, 296, 308, 0, 208, 0, 207, 236, 206, 0, 0, 307, 300, 338, 0, 331, 414,
  401, 0, 0, 200, 210, 216, 214, 0, 0, 340, 292, 411, 398, 0, 0, 316, 308, 208, 0, 207, 315, 317,
  0, 0, 506, 487, 396, 0, 411, 427, 409, 0, 0, 312, 319, 317, 0, 297, 399, 410, 0, 0, 507, 509,
  419, 0, 405, 516, 532, 0, 0, 587, 637, 507, 0, 523, 426, 418, 0, 0, 200, 206, 211, 205, 0, 0,
  326, 311, 423, 0, 408, 302, 310, 0, 0, 226, 215, 296, 0, 302, 402, 407, 0, 0, 327, 303, 412, 0,
  409, 503, 531, 0, 0, 346, 297, 452, 0, 424, 321, 306, 0, 0, 204, 222]

theorem paths_eq : openPaths subDepth (top 450) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 450) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 29 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 30 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 32 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 34 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 42 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 58 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 62 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 82 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 86 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 88 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 93 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 121 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 135 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 141 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 143 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 145 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 149 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 152 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 153 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 158 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 161 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 163 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 168 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 173 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 176 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 178 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 182 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 187 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 189 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 190 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 194 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 198 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 202 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 203 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 204 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 206 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 207 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 208 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 212 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 215 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 217 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 220 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 221 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 222 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 224 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 225 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 226 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 229 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 230 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 231 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 233 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 234 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 235 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 239 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 244 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 246 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 248 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 250 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 255 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 258 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 259 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 263 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 266 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 267 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 273 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 450) :=
  covered_of_runs (top_valid 450) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part450
