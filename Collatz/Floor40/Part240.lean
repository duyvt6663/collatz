import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 240 of 530 (188 runs). -/

namespace Collatz.Floor40.Part240

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 48, 112, 24, 88, 120, 4, 20, 84, 52, 2, 66, 34, 98, 18, 82, 114, 106, 26, 58, 122, 6,
  70, 38, 102, 22, 86, 54, 118, 14, 78, 46, 110, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 307, 304, 300, 0, 300, 409, 447, 0, 329, 316, 0, 0, 210, 209, 208, 225, 0, 0, 316, 303, 215,
  203, 0, 0, 209, 202, 298, 0, 329, 206, 214, 0, 0, 225, 191, 417, 0, 397, 308, 301, 0, 0, 211,
  211, 316, 0, 312, 199, 203, 0, 0, 303, 317, 210, 219, 0, 0, 198, 218, 200, 0, 196, 0, 197, 200,
  308, 0, 308, 413, 418, 0, 0, 502, 522, 323, 0, 322, 410, 410, 0, 0, 318, 313, 205, 0, 208, 411,
  433, 0, 0, 311, 299, 219, 0, 208, 299, 305, 0, 0, 300, 311, 447, 0, 404, 0, 233, 213, 307, 0,
  332, 224, 224, 0, 0, 303, 306, 202, 0, 211, 433, 400, 0, 0, 318, 311, 300, 0, 332, 415, 395, 0,
  0, 498, 521, 422, 0, 398, 403, 412, 0, 0, 515, 509, 310, 0, 317, 412, 401, 0, 0, 403, 412, 506,
  0, 510, 516, 505, 0, 0, 592, 602, 310, 0, 300, 217, 203, 0, 0, 202, 200, 311, 296, 0, 0, 216,
  210, 424, 0, 419, 298, 295, 0, 0, 532, 513, 412, 0, 422, 404, 414, 0, 0, 309, 358, 211, 0, 194,
  316, 297, 0, 0, 331, 304, 403, 0, 428, 224, 202, 0, 209, 0, 201, 314, 301, 0, 0, 434, 416, 315,
  0, 304, 193, 210, 0, 0, 326, 303, 316, 0, 330, 224, 220, 0, 0, 205, 217, 0, 329, 316, 405, 0,
  413, 299, 319, 0, 0, 216, 209, 412, 0, 408, 531, 494, 0, 0, 320, 308, 412, 0, 406, 195, 224, 0,
  0, 309, 305, 209, 230, 0, 0, 207, 209, 302, 0, 299, 297, 329, 0, 0, 432, 396]

theorem paths_eq : openPaths subDepth (top 240) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 240) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 15 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 34 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 66 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 70 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 73 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 74 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 75 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 100 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 120 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 121 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 125 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 128 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 130 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 133 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 134 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 135 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 138 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 139 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 142 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 143 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 144 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 147 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 148 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 151 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 152 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 153 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 155 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 156 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 157 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 160 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 161 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 162 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 165 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 170 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 172 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 177 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 179 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 181 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 184 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 185 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 186 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 189 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 190 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 194 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 198 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 202 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 204 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 206 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 208 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 213 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 217 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 218 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 221 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 226 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 228 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 231 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 239 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 242 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 244 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 249 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 252 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 253 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 256 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 258 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 260 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 262 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 266 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 271 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 275 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 277 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 281 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 282 := forall_lt_chunk a104 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 240) :=
  covered_of_runs (top_valid 240) paths_eq (by decide) (by decide)
    (fun i hi => a105 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part240
