import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 56 of 530 (188 runs). -/

namespace Collatz.Floor40.Part056

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 112, 24, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 92,
  60, 124, 2, 66, 34, 98, 18, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 113, 5, 69, 101, 13, 77, 45, 29, 93, 3, 67,
  35, 99, 19, 83, 51, 115, 75, 43, 107, 27, 91, 59, 123, 7, 39, 103, 87, 15, 79, 47, 111, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  406, 412, 0, 0, 328, 309, 209, 0, 204, 311, 308, 0, 0, 207, 208, 301, 0, 329, 0, 219, 208, 220,
  214, 0, 231, 0, 203, 303, 308, 0, 0, 434, 426, 506, 0, 495, 323, 304, 0, 0, 433, 419, 306, 0,
  313, 196, 234, 0, 0, 425, 421, 308, 0, 309, 198, 200, 0, 0, 304, 298, 318, 0, 300, 422, 398, 0,
  197, 0, 211, 312, 290, 0, 0, 210, 230, 320, 0, 298, 217, 209, 0, 0, 404, 407, 307, 0, 323, 197,
  202, 0, 211, 0, 206, 308, 319, 0, 0, 205, 220, 308, 0, 331, 310, 318, 0, 0, 457, 442, 406, 0,
  427, 298, 330, 0, 0, 412, 411, 520, 0, 514, 428, 415, 0, 0, 505, 498, 519, 0, 539, 622, 624, 0,
  0, 315, 300, 412, 0, 406, 502, 504, 0, 0, 402, 425, 416, 0, 424, 316, 320, 0, 0, 220, 205, 294,
  0, 298, 494, 554, 0, 0, 409, 415, 392, 0, 406, 302, 295, 0, 0, 310, 310, 195, 0, 198, 202, 217,
  0, 231, 0, 239, 209, 0, 216, 324, 292, 0, 203, 0, 220, 0, 305, 315, 405, 0, 416, 296, 300, 0,
  309, 0, 302, 210, 219, 0, 310, 302, 0, 0, 207, 218, 395, 0, 414, 311, 307, 0, 0, 304, 300, 436,
  0, 424, 489, 499, 0, 0, 409, 412, 206, 197, 0, 0, 309, 300, 206, 0, 217, 314, 290, 0, 0, 426,
  433, 318, 0, 305, 210, 217, 0, 0, 215, 209, 206, 211, 0, 0, 299, 344, 228, 213, 0, 214, 202, 0,
  0, 330, 343, 308, 0, 296, 409, 421, 0, 203, 0, 204, 321, 316, 0, 0, 202, 200]

theorem paths_eq : openPaths subDepth (top 56) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 56) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 36 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 40 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 44 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 49 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 53 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 58 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 70 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 86 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 90 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 107 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 108 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 110 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 112 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 116 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 117 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 119 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 120 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 121 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 124 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 125 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 126 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 128 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 129 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 130 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 133 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 135 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 137 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 138 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 139 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 142 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 143 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 144 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 146 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 148 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 153 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 156 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 157 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 160 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 161 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 162 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 165 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 171 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 180 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 184 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 190 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 196 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 200 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 204 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 208 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 210 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 212 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 214 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 218 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 221 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 222 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 223 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 226 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 227 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 229 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 233 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 237 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 241 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 242 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 245 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 250 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 253 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 257 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 261 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 266 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 269 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 271 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 275 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 277 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 56) :=
  covered_of_runs (top_valid 56) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part056
