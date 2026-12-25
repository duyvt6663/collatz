import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 178 of 530 (188 runs). -/

namespace Collatz.Floor40.Part178

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 100, 20, 84, 52, 116, 12, 44,
  108, 92, 34, 98, 18, 82, 50, 10, 74, 106, 6, 70, 38, 118, 1, 65, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 117, 29, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115,
  11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  225, 0, 209, 317, 300, 0, 0, 295, 348, 402, 0, 409, 0, 204, 205, 315, 0, 303, 206, 196, 0, 0,
  330, 336, 201, 0, 201, 419, 433, 0, 0, 292, 334, 310, 0, 308, 406, 412, 0, 0, 503, 539, 391, 0,
  397, 211, 202, 0, 0, 313, 293, 219, 204, 0, 0, 196, 195, 315, 0, 305, 302, 291, 0, 0, 410, 403,
  206, 0, 209, 0, 218, 203, 308, 0, 318, 0, 211, 211, 297, 306, 0, 0, 209, 200, 307, 0, 331, 438,
  418, 0, 0, 301, 307, 216, 207, 0, 0, 306, 368, 209, 219, 0, 300, 0, 300, 204, 218, 0, 0, 200,
  207, 218, 221, 0, 202, 251, 0, 0, 310, 308, 211, 208, 0, 0, 204, 225, 312, 0, 306, 295, 321, 0,
  0, 397, 414, 421, 0, 398, 491, 500, 0, 0, 313, 324, 415, 0, 422, 301, 317, 0, 0, 221, 201, 416,
  0, 396, 313, 332, 0, 0, 427, 415, 311, 0, 309, 232, 220, 0, 0, 307, 313, 215, 0, 234, 310, 314,
  0, 210, 0, 208, 0, 216, 205, 208, 199, 0, 0, 319, 328, 312, 0, 302, 410, 415, 0, 0, 501, 503,
  400, 0, 419, 402, 402, 0, 0, 300, 309, 227, 0, 201, 302, 304, 0, 0, 411, 430, 511, 0, 526, 505,
  495, 0, 0, 613, 609, 342, 0, 315, 402, 417, 0, 0, 514, 535, 407, 0, 406, 315, 305, 0, 0, 205,
  208, 404, 0, 419, 294, 318, 0, 0, 200, 236, 207, 208, 0, 0, 290, 301, 204, 0, 202, 313, 305, 0,
  0, 290, 304, 406, 0, 424, 407, 416, 0, 0, 310, 306, 428, 0, 448, 481, 502, 0]

theorem paths_eq : openPaths subDepth (top 178) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 178) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 32 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 37 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 40 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 61 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 65 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 72 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 79 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 104 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 109 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 112 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 118 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 120 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 125 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 128 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 130 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 134 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 137 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 138 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 139 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 142 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 144 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 146 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 148 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 153 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 155 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 161 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 164 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 169 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 181 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 184 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 188 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 191 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 193 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 196 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 197 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 198 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 200 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 201 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 202 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 206 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 210 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 214 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 215 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 216 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 218 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 219 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 220 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 223 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 224 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 225 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 228 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 229 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 232 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 233 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 234 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 236 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 238 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 243 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 245 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 247 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 252 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 257 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 261 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 265 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 267 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 269 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 270 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 271 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 275 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 278 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 279 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 280 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 178) :=
  covered_of_runs (top_valid 178) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part178
