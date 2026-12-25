import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 297 of 530 (188 runs). -/

namespace Collatz.Floor40.Part297

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 72, 40, 104, 24, 88, 56, 120, 4, 36, 100, 12, 76, 44, 108, 92,
  60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22,
  86, 54, 118, 14, 78, 46, 110, 30, 94, 126, 81, 49, 113, 9, 73, 25, 57, 121, 13, 45, 109, 93, 67,
  19, 83, 115, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 312, 312, 212, 0, 215, 425, 400, 0, 0, 320, 298, 300, 0, 295, 402, 408, 0, 0, 518, 497, 424,
  0, 424, 0, 224, 209, 302, 0, 302, 209, 223, 0, 0, 317, 304, 392, 0, 417, 312, 313, 0, 0, 214,
  204, 212, 0, 198, 0, 218, 193, 294, 0, 312, 0, 215, 217, 312, 0, 315, 317, 321, 0, 0, 425, 413,
  234, 204, 0, 0, 310, 300, 215, 0, 225, 301, 301, 0, 0, 438, 439, 488, 0, 491, 417, 407, 0, 0,
  491, 515, 594, 0, 602, 511, 499, 0, 0, 403, 417, 501, 0, 518, 428, 425, 0, 0, 438, 431, 308, 0,
  349, 199, 210, 0, 0, 294, 311, 317, 0, 322, 411, 420, 0, 0, 431, 416, 306, 0, 297, 410, 421, 0,
  0, 505, 500, 297, 0, 297, 420, 416, 0, 0, 295, 313, 205, 0, 214, 401, 417, 0, 0, 296, 305, 215,
  0, 212, 310, 324, 0, 0, 206, 202, 324, 0, 328, 0, 206, 205, 0, 225, 213, 307, 0, 304, 203, 196,
  0, 0, 299, 321, 209, 0, 207, 314, 0, 310, 0, 413, 428, 321, 0, 328, 220, 0, 222, 0, 214, 205,
  307, 0, 299, 0, 212, 211, 207, 0, 215, 204, 0, 208, 318, 320, 0, 218, 0, 245, 0, 203, 249, 311,
  0, 297, 220, 201, 0, 0, 292, 310, 428, 0, 419, 296, 291, 0, 0, 196, 211, 321, 0, 315, 423, 453,
  0, 0, 303, 328, 200, 0, 210, 342, 318, 0, 0, 200, 195, 222, 0, 237, 0, 414, 406, 314, 0, 315,
  231, 205, 0, 0, 313, 313, 509, 0, 505, 422, 407, 0, 0, 422, 419, 316, 0, 310]

theorem paths_eq : openPaths subDepth (top 297) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 297) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 19 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 20 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 34 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 36 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 40 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 81 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 83 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 84 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 85 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 88 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 89 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 90 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 92 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 93 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 94 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 97 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 98 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 99 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 101 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 102 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 103 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 106 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 107 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 110 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 115 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 117 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 120 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 121 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 124 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 125 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 128 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 130 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 133 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 134 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 137 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 139 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 143 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 147 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 148 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 152 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 156 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 160 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 164 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 173 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 178 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 185 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 188 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 191 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 196 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 200 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 204 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 209 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 211 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 217 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 221 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 226 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 228 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 230 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 232 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 237 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 240 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 241 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 245 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 249 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 253 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 257 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 260 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 263 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 268 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 270 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 272 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 273 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 274 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 277 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 278 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 281 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 297) :=
  covered_of_runs (top_valid 297) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part297
