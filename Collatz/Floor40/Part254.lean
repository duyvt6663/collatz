import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 254 of 530 (188 runs). -/

namespace Collatz.Floor40.Part254

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 42, 106, 26, 90, 58, 122,
  70, 38, 102, 14, 78, 46, 110, 30, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25,
  89, 121, 5, 21, 85, 53, 13, 45, 109, 29, 93, 61, 125, 19, 51, 115, 11, 75, 91, 59, 123, 79, 47,
  111, 31]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  205, 209, 0, 0, 308, 313, 202, 0, 209, 312, 320, 0, 0, 428, 406, 310, 0, 307, 213, 202, 0, 0,
  320, 312, 421, 0, 410, 510, 514, 0, 0, 427, 407, 408, 0, 426, 311, 306, 0, 0, 229, 218, 300, 0,
  305, 415, 418, 0, 0, 334, 306, 413, 0, 404, 492, 496, 0, 0, 605, 603, 529, 0, 509, 421, 408, 0,
  0, 490, 508, 423, 0, 404, 508, 494, 0, 0, 324, 319, 433, 0, 413, 309, 303, 0, 0, 211, 228, 412,
  0, 416, 303, 298, 0, 0, 202, 197, 323, 0, 305, 305, 329, 0, 0, 421, 457, 408, 0, 410, 339, 307,
  0, 0, 407, 404, 492, 0, 531, 209, 198, 0, 201, 0, 219, 311, 309, 0, 0, 431, 414, 339, 0, 304,
  227, 195, 0, 0, 314, 299, 218, 220, 0, 0, 304, 302, 216, 0, 215, 0, 301, 327, 212, 0, 206, 442,
  417, 0, 0, 301, 313, 208, 0, 201, 0, 206, 209, 336, 0, 299, 407, 404, 0, 0, 321, 304, 435, 0,
  430, 518, 507, 0, 0, 299, 313, 414, 0, 411, 305, 315, 0, 0, 226, 202, 396, 0, 421, 302, 316, 0,
  0, 218, 201, 299, 0, 312, 198, 211, 0, 0, 312, 304, 220, 211, 0, 0, 220, 214, 309, 0, 312, 209,
  219, 0, 0, 213, 203, 208, 213, 0, 209, 0, 204, 308, 337, 0, 0, 421, 412, 300, 0, 302, 201, 205,
  0, 0, 303, 343, 219, 205, 0, 202, 0, 211, 312, 323, 0, 0, 235, 200, 316, 0, 322, 312, 311, 0, 0,
  315, 322, 431, 0, 408, 221, 214, 0, 0, 295, 321, 212, 0, 209, 214, 210, 0]

theorem paths_eq : openPaths subDepth (top 254) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 254) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 27 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 28 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 31 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 32 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 35 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 37 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 42 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 46 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 50 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 53 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 54 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 55 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 58 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 59 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 60 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 62 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 63 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 64 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 67 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 68 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 69 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 71 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 72 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 73 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 76 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 78 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 80 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 82 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 87 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 89 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 91 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 96 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 99 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 103 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 104 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 105 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 107 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 109 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 113 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 114 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 116 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 118 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 123 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 127 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 128 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 131 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 136 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 138 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 143 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 150 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 153 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 154 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 158 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 163 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 176 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 177 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 178 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 181 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 183 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 185 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 187 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 192 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 194 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 196 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 201 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 204 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 209 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 214 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 218 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 223 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 226 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 231 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 235 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 239 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 244 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 246 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 251 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 253 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 258 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 261 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 265 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 271 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 254) :=
  covered_of_runs (top_valid 254) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part254
