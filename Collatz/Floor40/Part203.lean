import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 203 of 530 (188 runs). -/

namespace Collatz.Floor40.Part203

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122,
  6, 70, 38, 22, 86, 54, 118, 78, 46, 110, 1, 33, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 53, 117, 13, 29, 93, 61, 3, 67, 99, 19, 83, 27, 59, 123, 39, 87, 55, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  297, 305, 0, 0, 213, 215, 420, 0, 422, 329, 301, 0, 0, 316, 329, 407, 0, 418, 493, 515, 0, 0,
  409, 415, 210, 199, 0, 0, 300, 317, 239, 0, 205, 300, 319, 0, 0, 409, 409, 301, 0, 302, 212, 202,
  0, 0, 295, 306, 418, 0, 412, 304, 304, 0, 0, 237, 202, 410, 0, 400, 505, 509, 0, 0, 306, 303,
  401, 0, 411, 405, 394, 0, 0, 297, 328, 453, 0, 458, 500, 537, 0, 0, 595, 588, 529, 0, 512, 407,
  405, 0, 0, 510, 505, 319, 0, 310, 230, 212, 0, 0, 420, 448, 313, 0, 345, 243, 204, 0, 211, 0,
  200, 304, 302, 0, 0, 204, 214, 309, 0, 305, 292, 293, 0, 0, 394, 409, 407, 0, 425, 301, 307, 0,
  0, 422, 402, 526, 0, 512, 311, 305, 0, 0, 213, 215, 238, 0, 191, 0, 301, 315, 204, 0, 211, 456,
  413, 0, 0, 332, 335, 198, 201, 0, 0, 307, 299, 203, 0, 210, 0, 205, 216, 223, 203, 0, 0, 314,
  309, 424, 0, 415, 323, 290, 0, 0, 205, 224, 300, 0, 302, 409, 411, 0, 0, 294, 322, 443, 0, 431,
  515, 501, 0, 0, 323, 303, 404, 0, 423, 308, 332, 0, 0, 216, 205, 312, 0, 301, 195, 239, 0, 0,
  431, 416, 306, 0, 314, 220, 215, 0, 201, 0, 216, 325, 304, 0, 0, 201, 219, 301, 0, 316, 210, 210,
  0, 0, 203, 199, 437, 420, 0, 0, 321, 312, 306, 290, 0, 0, 195, 211, 317, 0, 304, 203, 219, 0,
  215, 0, 197, 309, 292, 0, 206, 232, 0, 217, 214, 0, 0, 305, 299, 205, 0, 207]

theorem paths_eq : openPaths subDepth (top 203) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 203) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 18 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 22 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 37 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 41 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 48 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 50 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 52 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 57 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 59 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 60 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 61 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 64 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 66 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 68 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 69 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 73 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 75 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 77 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 78 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 79 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 82 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 83 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 84 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 86 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 87 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 88 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 91 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 93 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 96 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 100 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 101 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 104 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 108 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 112 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 117 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 120 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 124 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 125 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 126 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 128 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 130 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 134 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 135 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 137 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 138 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 142 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 146 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 149 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 153 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 154 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 158 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 163 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 165 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 170 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 177 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 179 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 181 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 186 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 189 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 190 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 194 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 197 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 198 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 199 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 202 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 204 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 206 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 208 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 213 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 216 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 220 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 221 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 224 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 228 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 232 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 237 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 240 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 245 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 247 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 251 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 253 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 258 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 261 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 266 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 270 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 274 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 278 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 203) :=
  covered_of_runs (top_valid 203) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part203
