import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 53 of 530 (188 runs). -/

namespace Collatz.Floor40.Part053

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 12, 76, 44, 108, 28, 92,
  124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 62, 126, 17, 81, 113, 41, 105, 25, 89, 57, 13, 77, 45, 125, 99, 19,
  51, 115, 11, 75, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  355, 0, 288, 416, 412, 0, 0, 309, 301, 206, 0, 200, 413, 408, 0, 0, 525, 493, 328, 0, 299, 402,
  410, 0, 0, 210, 213, 307, 0, 310, 0, 229, 200, 210, 0, 206, 326, 322, 0, 0, 320, 297, 399, 0,
  423, 319, 304, 0, 0, 196, 201, 209, 0, 214, 409, 0, 410, 301, 330, 0, 0, 207, 201, 308, 0, 330,
  205, 211, 0, 0, 299, 323, 222, 201, 0, 0, 417, 408, 507, 0, 511, 325, 296, 0, 0, 414, 397, 417,
  0, 405, 545, 539, 0, 0, 516, 520, 629, 0, 593, 299, 342, 0, 0, 435, 423, 492, 0, 502, 412, 414,
  0, 0, 414, 420, 315, 0, 303, 203, 214, 0, 0, 302, 337, 518, 0, 512, 425, 392, 0, 0, 394, 403,
  326, 0, 298, 211, 209, 0, 0, 304, 305, 306, 0, 340, 418, 419, 0, 0, 307, 316, 200, 0, 206, 416,
  414, 0, 0, 316, 309, 200, 0, 208, 0, 219, 203, 320, 0, 302, 0, 226, 204, 305, 0, 317, 0, 196,
  208, 0, 295, 327, 200, 0, 216, 300, 321, 0, 0, 437, 417, 338, 0, 298, 312, 296, 0, 0, 210, 198,
  208, 0, 206, 0, 219, 208, 224, 0, 210, 212, 226, 0, 196, 0, 206, 306, 306, 0, 0, 211, 222, 298,
  0, 315, 0, 212, 199, 202, 0, 208, 318, 300, 0, 0, 321, 315, 417, 0, 409, 220, 215, 0, 0, 307,
  298, 319, 0, 309, 432, 417, 0, 243, 0, 203, 304, 297, 0, 0, 210, 211, 318, 0, 304, 206, 201, 0,
  0, 423, 419, 315, 0, 309, 294, 317, 0, 0, 405, 416, 514, 0, 500, 407, 401, 0]

theorem paths_eq : openPaths subDepth (top 53) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 53) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 37 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 58 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 78 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 80 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 81 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 85 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 86 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 87 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 89 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 90 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 91 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 94 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 95 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 96 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 98 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 99 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 103 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 104 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 105 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 107 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 108 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 109 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 112 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 113 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 116 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 121 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 123 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 125 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 126 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 127 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 131 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 134 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 139 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 141 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 144 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 145 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 149 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 153 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 154 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 158 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 163 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 171 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 183 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 191 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 193 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 198 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 207 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 212 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 219 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 223 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 233 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 236 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 245 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 247 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 251 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 253 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 258 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 261 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 265 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 266 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 269 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 271 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 280 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 53) :=
  covered_of_runs (top_valid 53) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part053
