import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 446 of 530 (188 runs). -/

namespace Collatz.Floor40.Part446

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 62, 126, 1, 65, 33, 17, 81, 49, 113, 73, 41, 105, 25, 5, 69, 37, 101,
  21, 85, 53, 117, 13, 45, 109, 29, 93, 61, 125, 3, 67, 99, 51, 7, 71, 39, 15, 79, 111, 31, 95]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 436, 417, 300, 0, 326, 414, 423, 0, 0, 513, 502, 310, 0, 306, 411, 439, 0, 0, 304, 321, 225,
  0, 203, 515, 490, 0, 0, 405, 428, 613, 0, 585, 505, 489, 0, 0, 447, 421, 284, 0, 308, 423, 401,
  0, 0, 502, 502, 216, 0, 215, 311, 310, 0, 0, 304, 291, 398, 0, 403, 0, 208, 218, 301, 0, 323,
  209, 196, 0, 0, 301, 312, 202, 0, 205, 406, 413, 0, 0, 306, 315, 332, 0, 312, 405, 404, 0, 0,
  538, 506, 403, 0, 393, 311, 309, 0, 0, 420, 409, 325, 0, 310, 197, 210, 0, 0, 315, 323, 219, 0,
  202, 205, 208, 0, 0, 221, 206, 314, 0, 318, 218, 253, 0, 0, 502, 515, 408, 0, 423, 413, 416, 0,
  0, 310, 293, 201, 0, 198, 307, 310, 0, 0, 309, 320, 422, 0, 404, 312, 296, 0, 0, 206, 224, 418,
  0, 422, 306, 305, 0, 0, 218, 203, 206, 212, 0, 0, 298, 302, 322, 0, 301, 203, 203, 0, 0, 223,
  209, 302, 303, 0, 0, 220, 219, 402, 0, 414, 324, 309, 0, 199, 0, 203, 319, 310, 0, 0, 202, 208,
  218, 0, 206, 210, 210, 0, 0, 302, 296, 295, 0, 289, 407, 415, 0, 0, 426, 428, 300, 0, 316, 402,
  407, 0, 0, 503, 488, 213, 0, 214, 0, 214, 218, 311, 0, 311, 403, 408, 0, 0, 296, 317, 197, 0,
  215, 317, 300, 0, 0, 222, 203, 316, 0, 302, 0, 227, 215, 0, 208, 205, 294, 0, 310, 213, 202, 0,
  0, 212, 224, 0, 425, 449, 305, 0, 298, 0, 309, 310, 210, 0, 220, 310, 342, 0]

theorem paths_eq : openPaths subDepth (top 446) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 446) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 11 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 12 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 15 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 16 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 30 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 32 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 33 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 34 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 37 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 38 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 41 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 43 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 46 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 47 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 50 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 52 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 56 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 59 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 62 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 65 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 70 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 72 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 75 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 76 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 80 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 83 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 85 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 88 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 89 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 90 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 93 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 97 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 98 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 101 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 106 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 108 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 112 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 117 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 120 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 124 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 126 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 128 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 129 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 130 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 134 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 138 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 142 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 144 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 146 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 153 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 155 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 157 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 162 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 170 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 175 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 178 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 183 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 185 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 192 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 196 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 200 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 205 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 207 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 210 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 211 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 215 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 218 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 220 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 223 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 224 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 227 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 231 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 234 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 235 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 239 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 243 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 251 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 256 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 260 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 265 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 268 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 269 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 272 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 279 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 446) :=
  covered_of_runs (top_valid 446) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part446
