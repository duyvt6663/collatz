import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 431 of 530 (188 runs). -/

namespace Collatz.Floor40.Part431

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  96, 16, 48, 112, 84, 52, 116, 12, 76, 28, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42,
  106, 26, 90, 58, 70, 22, 86, 118, 78, 46, 110, 30, 94, 62, 126, 1, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125,
  3, 67, 35, 99, 19, 83, 51, 115, 75, 43, 107, 27, 91, 59, 123, 7, 39, 103, 15, 79, 47, 111, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  211, 0, 236, 193, 208, 0, 206, 0, 213, 305, 298, 0, 196, 0, 219, 313, 294, 0, 0, 209, 208, 319,
  0, 313, 210, 206, 0, 297, 301, 0, 406, 0, 434, 333, 314, 0, 0, 314, 307, 451, 0, 403, 514, 493,
  0, 0, 402, 399, 420, 0, 420, 292, 311, 0, 0, 216, 210, 300, 0, 293, 304, 319, 0, 0, 407, 424,
  320, 0, 291, 208, 215, 0, 0, 322, 318, 207, 0, 215, 210, 218, 0, 204, 227, 0, 246, 215, 0, 0,
  311, 314, 201, 205, 0, 225, 0, 198, 306, 306, 0, 0, 199, 206, 298, 0, 321, 393, 416, 0, 0, 316,
  325, 222, 0, 197, 227, 214, 0, 202, 0, 202, 311, 301, 0, 0, 400, 413, 334, 0, 323, 208, 206, 0,
  0, 308, 312, 415, 0, 411, 312, 316, 0, 0, 414, 404, 499, 0, 497, 306, 311, 0, 0, 398, 410, 320,
  0, 304, 219, 206, 0, 0, 333, 319, 417, 0, 422, 510, 520, 0, 0, 423, 408, 485, 0, 485, 593, 579,
  0, 0, 505, 503, 415, 0, 408, 503, 525, 0, 0, 430, 406, 409, 0, 414, 318, 307, 0, 0, 200, 245,
  322, 0, 301, 306, 299, 0, 0, 418, 417, 328, 0, 329, 206, 228, 0, 0, 461, 420, 324, 0, 306, 334,
  304, 0, 0, 407, 421, 490, 0, 511, 434, 420, 0, 204, 0, 212, 310, 306, 0, 0, 212, 206, 339, 0,
  332, 408, 407, 0, 0, 302, 300, 219, 0, 201, 212, 200, 0, 206, 0, 193, 313, 319, 0, 223, 0, 219,
  311, 311, 0, 0, 301, 323, 403, 0, 414, 0, 226, 217, 329, 0, 317, 229, 202, 0]

theorem paths_eq : openPaths subDepth (top 431) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 431) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 21 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 41 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 47 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 48 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 57 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 64 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 93 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 121 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 125 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 133 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 143 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 144 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 146 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 147 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 151 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 152 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 155 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 160 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 162 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 164 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 165 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 166 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 169 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 170 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 171 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 173 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 174 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 175 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 178 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 179 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 180 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 182 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 183 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 184 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 187 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 188 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 189 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 191 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 193 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 198 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 201 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 205 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 206 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 209 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 214 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 215 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 218 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 220 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 224 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 225 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 227 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 228 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 229 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 233 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 235 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 240 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 243 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 244 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 248 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 252 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 264 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 278 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 431) :=
  covered_of_runs (top_valid 431) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part431
