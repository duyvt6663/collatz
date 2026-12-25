import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 228 of 530 (188 runs). -/

namespace Collatz.Floor40.Part228

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 16, 80, 88, 56, 120, 100, 20, 52, 116, 2, 66, 34, 98, 82, 50, 114, 74, 26, 90, 122, 6,
  70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73,
  41, 105, 25, 89, 57, 121, 5, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67,
  99, 19, 83, 51, 115, 11, 43, 107, 7, 71, 39, 103, 23, 87, 55, 119, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  334, 289, 0, 0, 426, 421, 299, 0, 303, 0, 329, 317, 214, 0, 201, 0, 211, 203, 321, 0, 316, 208,
  204, 0, 0, 211, 201, 203, 0, 211, 0, 212, 219, 302, 0, 302, 202, 0, 197, 310, 317, 0, 0, 321,
  300, 413, 0, 452, 0, 236, 217, 304, 0, 313, 215, 207, 0, 203, 0, 200, 203, 0, 210, 315, 301, 0,
  203, 0, 204, 309, 309, 0, 0, 426, 411, 495, 0, 542, 412, 412, 0, 0, 395, 467, 298, 0, 313, 196,
  200, 0, 0, 322, 314, 320, 0, 320, 418, 424, 0, 0, 308, 306, 200, 0, 210, 300, 308, 0, 0, 196,
  219, 199, 0, 205, 0, 402, 405, 304, 0, 298, 195, 208, 0, 0, 309, 315, 498, 0, 512, 406, 403, 0,
  0, 410, 419, 311, 0, 323, 290, 310, 0, 0, 429, 433, 517, 0, 503, 421, 417, 0, 0, 489, 486, 608,
  0, 646, 523, 499, 0, 0, 408, 426, 223, 0, 195, 0, 206, 222, 310, 0, 307, 448, 395, 0, 0, 294,
  315, 221, 0, 223, 309, 320, 0, 0, 406, 426, 304, 0, 304, 418, 432, 0, 0, 488, 510, 325, 0, 305,
  420, 461, 0, 0, 300, 307, 211, 0, 209, 214, 213, 0, 0, 297, 306, 221, 214, 0, 0, 205, 207, 314,
  0, 309, 312, 299, 0, 0, 410, 441, 217, 0, 212, 0, 204, 220, 294, 0, 299, 0, 329, 298, 221, 0,
  214, 448, 407, 0, 0, 293, 319, 292, 0, 311, 407, 414, 0, 0, 534, 502, 400, 0, 419, 0, 201, 212,
  311, 0, 313, 220, 209, 0, 0, 305, 302, 407, 0, 409, 303, 305, 0, 0, 245, 201]

theorem paths_eq : openPaths subDepth (top 228) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 228) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 64 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 73 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 74 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 75 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 77 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 82 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 86 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 93 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 97 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 101 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 105 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 113 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 124 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 126 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 128 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 129 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 130 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 133 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 134 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 139 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 143 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 144 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 146 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 147 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 148 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 151 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 152 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 153 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 155 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 156 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 157 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 160 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 161 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 164 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 168 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 171 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 172 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 176 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 180 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 184 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 185 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 188 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 190 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 193 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 194 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 195 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 207 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 212 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 217 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 221 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 223 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 230 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 234 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 238 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 240 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 243 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 244 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 248 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 251 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 253 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 256 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 257 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 258 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 263 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 273 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 228) :=
  covered_of_runs (top_valid 228) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part228
