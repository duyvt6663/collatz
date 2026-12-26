import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 262 of 530 (188 runs). -/

namespace Collatz.Floor40.Part262

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 8, 40, 104, 56, 120, 76, 28, 92, 124, 2, 66, 98, 50, 10, 74, 42, 106, 26, 90, 58, 6,
  70, 38, 22, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73,
  41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 109, 29, 93, 61, 125, 19, 83,
  115, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 198, 207, 320, 0, 335, 200, 209, 0, 307, 0, 300, 0, 405, 403, 307, 0, 303, 212, 0, 210, 299,
  313, 0, 0, 209, 218, 0, 222, 206, 296, 0, 310, 0, 201, 207, 199, 0, 213, 319, 330, 0, 200, 0,
  195, 214, 0, 214, 0, 300, 309, 421, 0, 426, 310, 319, 0, 0, 214, 212, 355, 0, 320, 216, 212, 0,
  0, 210, 201, 300, 298, 0, 0, 213, 225, 200, 0, 198, 0, 300, 311, 203, 0, 227, 417, 429, 0, 0,
  333, 318, 517, 0, 513, 413, 405, 0, 0, 413, 425, 303, 0, 303, 199, 211, 0, 0, 310, 322, 307, 0,
  304, 413, 402, 0, 0, 526, 495, 603, 0, 588, 503, 509, 0, 0, 416, 396, 500, 0, 492, 423, 403, 0,
  0, 418, 420, 309, 0, 310, 201, 222, 0, 0, 305, 312, 313, 0, 314, 418, 419, 0, 0, 393, 431, 313,
  0, 311, 400, 415, 0, 0, 500, 500, 308, 0, 315, 406, 411, 0, 0, 293, 309, 206, 0, 200, 418, 403,
  0, 0, 502, 503, 316, 0, 299, 405, 418, 0, 0, 210, 212, 308, 0, 305, 0, 198, 200, 195, 0, 206,
  330, 301, 0, 0, 343, 314, 409, 0, 409, 0, 218, 208, 309, 0, 298, 0, 212, 208, 210, 220, 0, 0,
  312, 302, 213, 0, 217, 356, 316, 0, 0, 418, 412, 334, 0, 305, 225, 198, 0, 0, 307, 314, 404, 0,
  404, 304, 303, 0, 0, 205, 209, 314, 0, 295, 220, 205, 0, 0, 211, 204, 405, 413, 0, 0, 310, 303,
  199, 0, 223, 312, 316, 0, 0, 506, 512, 426, 0, 423, 401, 446, 0, 0, 311, 308]

theorem paths_eq : openPaths subDepth (top 262) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 262) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 50 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 53 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 60 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 63 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 68 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 73 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 77 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 80 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 84 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 85 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 89 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 90 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 92 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 93 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 94 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 97 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 98 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 101 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 106 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 117 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 120 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 121 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 124 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 125 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 126 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 128 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 129 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 130 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 133 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 134 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 137 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 142 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 144 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 147 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 148 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 151 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 152 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 155 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 157 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 160 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 161 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 162 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 165 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 166 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 170 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 174 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 175 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 178 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 179 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 183 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 184 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 191 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 195 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 216 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 225 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 233 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 240 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 242 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 244 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 249 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 252 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 257 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 259 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 263 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 267 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 271 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 272 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 273 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 281 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 262) :=
  covered_of_runs (top_valid 262) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part262
