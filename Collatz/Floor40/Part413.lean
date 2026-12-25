import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 413 of 530 (188 runs). -/

namespace Collatz.Floor40.Part413

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 96, 16, 80, 48, 8, 72, 104, 4, 68, 36, 116, 2, 66, 98, 18, 82, 50, 114, 10, 42, 106, 90, 6,
  70, 38, 102, 22, 86, 54, 118, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  67, 35, 99, 19, 83, 115, 27, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 303, 303, 219, 0, 199, 309, 312, 0, 0, 414, 386, 347, 0, 314, 0, 203, 203, 294, 0, 302, 0,
  223, 211, 307, 312, 0, 0, 202, 206, 209, 0, 206, 0, 234, 212, 0, 217, 216, 307, 0, 327, 0, 210,
  224, 215, 0, 206, 310, 314, 0, 0, 301, 311, 431, 0, 419, 236, 209, 0, 210, 0, 205, 296, 312, 0,
  220, 0, 208, 311, 0, 328, 214, 202, 0, 0, 453, 404, 317, 0, 312, 365, 311, 0, 0, 413, 393, 511,
  0, 519, 422, 423, 0, 216, 0, 213, 299, 302, 0, 0, 203, 194, 312, 0, 311, 393, 415, 0, 0, 310,
  317, 216, 0, 204, 308, 307, 0, 0, 408, 427, 511, 0, 531, 419, 419, 0, 0, 413, 420, 304, 0, 301,
  210, 206, 0, 0, 350, 293, 415, 0, 416, 501, 541, 0, 0, 508, 500, 588, 0, 605, 309, 312, 0, 0,
  404, 394, 494, 0, 505, 402, 481, 0, 0, 297, 314, 232, 0, 204, 412, 406, 0, 0, 304, 308, 200, 0,
  215, 0, 214, 212, 296, 0, 302, 209, 232, 0, 0, 308, 295, 302, 0, 304, 431, 431, 0, 0, 444, 397,
  325, 0, 336, 417, 421, 0, 0, 489, 498, 419, 0, 404, 303, 324, 0, 0, 234, 216, 303, 0, 295, 205,
  211, 0, 0, 315, 314, 207, 213, 0, 212, 0, 205, 0, 209, 218, 324, 0, 304, 412, 414, 0, 0, 512,
  499, 300, 0, 349, 406, 408, 0, 0, 296, 290, 207, 0, 201, 415, 418, 0, 0, 316, 302, 215, 0, 199,
  315, 302, 0, 0, 316, 326, 419, 0, 408, 0, 212, 200, 314, 0, 301, 218, 214, 0]

theorem paths_eq : openPaths subDepth (top 413) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 413) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 35 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 39 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 43 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 49 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 71 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 76 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 77 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 80 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 82 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 86 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 87 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 89 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 90 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 91 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 95 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 118 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 120 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 123 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 124 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 127 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 128 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 131 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 136 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 138 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 140 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 141 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 142 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 145 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 146 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 147 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 149 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 150 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 154 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 156 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 158 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 159 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 160 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 164 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 168 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 169 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 173 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 178 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 182 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 187 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 189 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 192 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 193 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 196 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 197 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 200 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 202 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 205 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 206 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 207 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 209 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 211 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 216 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 219 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 224 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 228 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 233 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 236 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 238 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 241 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 245 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 247 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 251 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 255 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 256 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 260 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 264 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 268 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 270 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 272 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 278 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 413) :=
  covered_of_runs (top_valid 413) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part413
