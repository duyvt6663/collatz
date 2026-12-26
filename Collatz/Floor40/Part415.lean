import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 415 of 530 (188 runs). -/

namespace Collatz.Floor40.Part415

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 28, 92, 60,
  124, 2, 66, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 65, 17, 81, 113, 21, 85, 53, 45, 109, 29, 93, 125, 3, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 59, 123, 39, 87, 55, 119, 15, 79, 47, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 211, 228, 313, 0, 326, 219, 207, 0, 0, 309, 297, 413, 0, 401, 325, 294, 0, 0, 209, 208, 205,
  0, 215, 311, 310, 0, 206, 0, 244, 0, 390, 414, 326, 0, 303, 218, 215, 0, 0, 324, 313, 508, 0,
  532, 414, 403, 0, 0, 425, 404, 317, 0, 323, 302, 301, 0, 0, 209, 213, 226, 0, 204, 0, 328, 309,
  210, 0, 226, 402, 406, 0, 0, 308, 295, 198, 0, 207, 306, 323, 0, 229, 0, 204, 221, 211, 0, 0,
  300, 324, 319, 0, 310, 405, 424, 0, 0, 411, 458, 505, 0, 492, 305, 301, 0, 0, 436, 406, 311, 0,
  316, 212, 241, 0, 0, 412, 420, 299, 0, 305, 497, 508, 0, 0, 409, 422, 399, 0, 411, 301, 300, 0,
  0, 513, 494, 425, 0, 401, 606, 598, 0, 0, 515, 482, 449, 0, 427, 301, 309, 0, 0, 410, 417, 519,
  0, 519, 323, 308, 0, 0, 420, 414, 328, 0, 298, 224, 200, 0, 213, 0, 208, 214, 0, 220, 300, 305,
  0, 221, 0, 203, 351, 296, 0, 0, 226, 211, 206, 0, 199, 217, 197, 0, 0, 305, 298, 404, 0, 407,
  292, 304, 0, 308, 0, 297, 522, 510, 0, 0, 425, 436, 401, 0, 419, 329, 323, 0, 0, 211, 221, 312,
  0, 335, 328, 329, 0, 0, 404, 423, 301, 0, 306, 220, 216, 0, 0, 433, 411, 339, 0, 306, 213, 213,
  0, 227, 0, 221, 338, 330, 0, 212, 197, 0, 228, 210, 0, 0, 322, 301, 206, 0, 205, 307, 305, 0, 0,
  213, 212, 211, 0, 205, 0, 331, 330, 206, 0, 221, 409, 410, 0, 0, 318, 302]

theorem paths_eq : openPaths subDepth (top 415) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 415) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 10 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 45 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 46 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 49 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 53 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 65 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 99 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 101 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 103 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 107 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 110 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 115 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 116 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 119 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 120 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 124 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 125 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 126 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 128 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 130 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 133 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 134 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 135 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 137 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 138 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 139 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 142 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 143 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 144 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 146 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 148 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 152 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 153 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 155 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 156 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 160 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 161 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 164 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 168 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 173 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 184 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 188 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 193 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 195 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 197 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 204 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 205 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 208 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 209 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 210 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 212 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 214 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 219 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 222 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 226 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 227 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 230 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 235 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 236 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 239 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 243 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 247 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 252 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 261 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 265 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 281 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 415) :=
  covered_of_runs (top_valid 415) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part415
