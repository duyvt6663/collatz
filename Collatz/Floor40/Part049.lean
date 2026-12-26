import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 49 of 530 (184 runs). -/

namespace Collatz.Floor40.Part049

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 12, 76, 44, 108, 28, 92,
  124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 62, 126, 17, 81, 113, 73, 41, 105, 25, 89, 57, 121, 99, 19, 51,
  115, 11, 75, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  308, 305, 0, 0, 419, 415, 306, 0, 310, 222, 206, 0, 0, 428, 409, 497, 0, 536, 315, 301, 0, 0,
  404, 429, 212, 0, 210, 322, 301, 0, 212, 0, 203, 210, 214, 0, 0, 336, 330, 303, 0, 311, 415, 400,
  0, 0, 310, 315, 216, 0, 241, 204, 219, 0, 412, 410, 0, 0, 317, 351, 214, 0, 222, 319, 307, 0, 0,
  229, 214, 295, 0, 320, 0, 221, 216, 413, 0, 397, 534, 496, 0, 0, 310, 306, 422, 0, 418, 410, 420,
  0, 0, 501, 510, 521, 0, 504, 615, 583, 0, 0, 336, 302, 417, 0, 417, 501, 499, 0, 0, 402, 397,
  421, 0, 420, 334, 317, 0, 0, 233, 201, 313, 0, 322, 515, 502, 0, 0, 407, 409, 429, 0, 430, 302,
  306, 0, 0, 215, 225, 344, 0, 311, 323, 331, 0, 0, 400, 420, 313, 0, 312, 198, 221, 0, 0, 428,
  410, 319, 0, 304, 205, 235, 0, 210, 0, 203, 334, 332, 0, 208, 0, 229, 298, 305, 0, 216, 0, 209,
  0, 200, 214, 307, 0, 311, 199, 200, 0, 0, 317, 315, 437, 0, 407, 313, 337, 0, 0, 210, 200, 214,
  200, 0, 0, 210, 212, 254, 211, 0, 0, 306, 330, 213, 0, 213, 293, 331, 0, 215, 0, 218, 205, 211,
  0, 0, 327, 310, 324, 0, 319, 405, 414, 0, 0, 225, 205, 316, 0, 328, 306, 306, 0, 0, 402, 409,
  230, 213, 0, 0, 306, 328, 219, 0, 198, 326, 310, 0, 0, 213, 204, 397, 0, 407, 319, 296, 0, 0,
  318, 307, 405, 0, 431, 492, 495, 0, 0, 418, 419]

theorem paths_eq : openPaths subDepth (top 49) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 49) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 22 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 55 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 78 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 79 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 82 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 84 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 86 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 87 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 88 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 91 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 92 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 93 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 95 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 96 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 97 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 100 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 102 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 104 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 105 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 106 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 109 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 111 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 113 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 115 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 120 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 123 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 124 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 127 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 128 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 129 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 131 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 133 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 138 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 141 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 145 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 146 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 149 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 154 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 155 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 158 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 162 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 171 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 174 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 182 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 189 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 191 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 193 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 198 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 210 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 219 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 224 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 233 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 236 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 244 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 248 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 252 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 256 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 258 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 260 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 262 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 266 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 269 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 270 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 49) :=
  covered_of_runs (top_valid 49) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part049
