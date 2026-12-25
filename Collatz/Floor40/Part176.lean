import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 176 of 530 (184 runs). -/

namespace Collatz.Floor40.Part176

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 106, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 41, 89, 57, 121, 5, 69, 37, 101,
  21, 85, 53, 117, 13, 77, 45, 109, 29, 61, 125, 23, 87, 55, 15, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 194, 213, 313, 0, 324, 307, 318, 0, 0, 412, 418, 399, 0, 403, 317, 298, 0, 0, 420, 429, 506,
  0, 554, 496, 536, 0, 0, 411, 407, 430, 0, 412, 310, 298, 0, 0, 532, 504, 449, 0, 418, 595, 594,
  0, 0, 516, 507, 208, 0, 216, 316, 317, 0, 219, 0, 210, 208, 215, 0, 0, 305, 295, 310, 0, 306,
  419, 436, 0, 0, 443, 443, 502, 0, 546, 307, 313, 0, 0, 413, 409, 318, 0, 309, 222, 204, 0, 0,
  421, 412, 325, 0, 311, 0, 206, 199, 299, 0, 318, 217, 219, 0, 0, 305, 302, 387, 0, 404, 313, 301,
  0, 0, 220, 215, 204, 0, 229, 299, 332, 0, 214, 0, 206, 0, 408, 421, 321, 0, 316, 216, 213, 0, 0,
  305, 317, 519, 0, 498, 406, 405, 0, 0, 409, 408, 314, 0, 295, 299, 308, 0, 0, 213, 207, 208, 0,
  203, 0, 301, 313, 210, 0, 211, 426, 402, 0, 0, 314, 308, 311, 0, 305, 410, 422, 0, 0, 316, 299,
  209, 0, 221, 321, 310, 0, 0, 205, 206, 203, 0, 208, 200, 221, 0, 213, 207, 0, 0, 312, 312, 202,
  0, 203, 504, 539, 0, 0, 430, 411, 424, 0, 425, 308, 311, 0, 0, 202, 207, 296, 0, 302, 322, 293,
  0, 0, 427, 414, 318, 0, 330, 245, 206, 0, 0, 422, 393, 306, 0, 310, 211, 211, 0, 223, 0, 215,
  326, 320, 0, 309, 324, 0, 0, 204, 205, 207, 0, 206, 0, 198, 202, 227, 231, 0, 0, 307, 320, 424,
  0, 413, 356, 315, 0, 0, 201, 210, 316, 0, 322]

theorem paths_eq : openPaths subDepth (top 176) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 176) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 20 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 21 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 23 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 30 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 32 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 34 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 37 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 38 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 39 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 41 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 42 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 43 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 46 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 47 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 50 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 52 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 57 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 62 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 65 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 67 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 70 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 71 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 72 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 74 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 75 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 79 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 80 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 83 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 88 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 89 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 96 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 99 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 104 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 107 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 109 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 114 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 118 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 124 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 128 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 133 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 135 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 137 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 138 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 139 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 142 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 143 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 146 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 153 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 158 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 170 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 176 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 184 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 188 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 192 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 197 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 201 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 202 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 205 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 207 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 209 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 211 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 216 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 219 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 223 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 224 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 227 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 232 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 233 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 240 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 244 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 252 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 257 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 262 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 264 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 273 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 176) :=
  covered_of_runs (top_valid 176) paths_eq (by decide) (by decide)
    (fun i hi => a99 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part176
