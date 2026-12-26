import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 1 of 530 (188 runs). -/

namespace Collatz.Floor40.Part001

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 58, 122, 86,
  54, 118, 14, 78, 46, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 41, 105, 25, 89, 57,
  121, 69, 37, 101, 21, 13, 77, 45, 109, 29, 61, 125, 3, 67, 35, 11, 75, 107, 27, 91, 47, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 232, 208, 299, 0, 299, 302, 303, 0, 0, 424, 407, 203, 200, 0, 0, 303, 301, 199, 0, 210, 312,
  314, 0, 0, 214, 217, 403, 0, 455, 300, 306, 0, 0, 302, 301, 443, 0, 418, 512, 503, 0, 0, 397,
  401, 510, 0, 503, 425, 421, 0, 0, 596, 603, 546, 0, 503, 402, 417, 0, 0, 318, 348, 388, 0, 422,
  511, 500, 0, 0, 306, 304, 413, 0, 415, 296, 314, 0, 0, 206, 208, 455, 0, 415, 491, 520, 0, 0,
  305, 311, 427, 0, 413, 560, 515, 0, 0, 464, 438, 403, 0, 401, 309, 310, 0, 0, 198, 235, 290, 0,
  303, 318, 319, 0, 0, 423, 431, 303, 0, 326, 222, 203, 0, 0, 450, 439, 319, 0, 308, 212, 211, 0,
  218, 0, 203, 307, 321, 0, 224, 204, 0, 0, 342, 306, 202, 0, 218, 291, 314, 0, 0, 222, 198, 196,
  0, 201, 0, 323, 354, 201, 0, 208, 432, 408, 0, 0, 307, 295, 209, 0, 228, 310, 303, 0, 0, 313,
  293, 412, 0, 419, 401, 398, 0, 0, 296, 315, 432, 0, 414, 494, 524, 0, 0, 212, 210, 218, 195, 0,
  0, 310, 333, 395, 0, 415, 308, 305, 0, 0, 199, 209, 302, 0, 303, 0, 217, 220, 297, 0, 303, 210,
  227, 0, 0, 226, 208, 319, 0, 297, 219, 204, 0, 0, 418, 441, 335, 0, 298, 218, 206, 0, 201, 0,
  209, 308, 300, 0, 0, 335, 330, 214, 0, 213, 204, 217, 0, 397, 414, 0, 0, 300, 306, 301, 289, 0,
  0, 227, 200, 306, 0, 301, 205, 204, 0, 199, 216, 0, 0, 322, 310, 221, 0, 220]

theorem paths_eq : openPaths subDepth (top 1) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 1) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 31 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 45 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 48 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 49 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 52 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 53 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 54 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 56 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 57 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 58 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 62 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 65 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 66 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 67 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 70 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 72 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 74 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 76 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 81 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 83 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 84 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 85 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 88 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 90 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 92 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 93 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 94 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 97 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 98 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 99 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 101 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 103 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 108 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 111 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 115 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 116 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 119 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 124 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 125 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 128 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 132 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 136 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 142 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 144 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 153 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 158 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 167 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 171 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 175 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 177 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 180 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 184 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 186 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 188 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 189 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 190 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 194 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 199 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 201 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 203 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 205 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 210 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 214 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 218 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 223 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 227 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 232 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 233 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 240 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 244 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 248 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 252 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 255 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 256 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 1) :=
  covered_of_runs (top_valid 1) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part001
