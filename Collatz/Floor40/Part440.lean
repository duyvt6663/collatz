import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 440 of 530 (188 runs). -/

namespace Collatz.Floor40.Part440

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 8, 72, 40, 104, 88, 56, 120, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92,
  60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 9, 41, 105, 89, 5, 69, 21, 53, 117, 77, 45, 109, 3,
  67, 35, 99, 19, 83, 51, 11, 75, 43, 107, 27, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79,
  111, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  212, 0, 203, 0, 211, 195, 337, 0, 303, 0, 205, 214, 328, 0, 300, 310, 302, 0, 0, 408, 417, 236,
  215, 0, 0, 304, 316, 204, 0, 209, 0, 199, 205, 302, 0, 313, 218, 218, 0, 0, 315, 303, 415, 0,
  407, 307, 310, 0, 0, 209, 203, 299, 0, 341, 396, 439, 0, 0, 509, 496, 423, 0, 421, 426, 418, 0,
  0, 294, 292, 212, 0, 225, 304, 316, 0, 0, 427, 412, 308, 0, 314, 416, 434, 0, 0, 499, 530, 305,
  0, 309, 425, 409, 0, 0, 304, 323, 205, 0, 212, 405, 429, 0, 0, 301, 312, 223, 0, 208, 299, 320,
  0, 0, 203, 207, 328, 0, 330, 0, 204, 207, 530, 0, 541, 421, 395, 0, 0, 420, 438, 334, 0, 309,
  211, 202, 0, 0, 322, 311, 333, 0, 305, 428, 427, 0, 0, 485, 507, 631, 0, 609, 546, 531, 0, 0,
  410, 423, 509, 0, 511, 401, 407, 0, 0, 425, 424, 312, 0, 301, 203, 0, 207, 0, 204, 215, 314, 0,
  322, 0, 199, 210, 0, 309, 300, 204, 0, 204, 298, 0, 321, 0, 417, 407, 307, 0, 309, 0, 215, 191,
  305, 0, 293, 203, 207, 0, 293, 0, 315, 437, 410, 0, 0, 306, 305, 201, 0, 213, 310, 294, 0, 0,
  211, 192, 205, 0, 213, 0, 445, 427, 293, 0, 311, 205, 219, 0, 0, 307, 300, 537, 0, 537, 419, 413,
  0, 0, 394, 399, 327, 0, 315, 0, 201, 206, 298, 0, 313, 209, 206, 0, 0, 314, 295, 418, 0, 405,
  305, 316, 0, 0, 201, 203, 225, 0, 208, 324, 314, 0, 209, 0, 207, 222, 0, 213]

theorem paths_eq : openPaths subDepth (top 440) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 440) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 22 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 64 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 68 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 72 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 77 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 80 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 82 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 85 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 86 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 87 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 90 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 91 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 95 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 99 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 100 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 104 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 108 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 112 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 116 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 120 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 122 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 123 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 124 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 127 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 128 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 131 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 136 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 138 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 141 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 142 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 145 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 146 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 147 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 149 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 150 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 151 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 154 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 155 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 156 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 158 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 159 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 160 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 163 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 164 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 167 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 172 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 176 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 181 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 183 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 191 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 198 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 201 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 208 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 216 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 220 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 224 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 227 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 235 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 237 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 239 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 240 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 241 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 244 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 246 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 250 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 254 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 259 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 261 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 263 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 265 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 279 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 440) :=
  covered_of_runs (top_valid 440) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part440
