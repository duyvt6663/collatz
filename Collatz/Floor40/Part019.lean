import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 19 of 530 (184 runs). -/

namespace Collatz.Floor40.Part019

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 100, 20, 84, 52, 116, 12, 44,
  108, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 89, 57, 121, 3, 67, 35, 99, 83,
  51, 115, 75, 27, 91, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  201, 216, 0, 0, 300, 305, 297, 0, 300, 402, 415, 0, 214, 0, 210, 333, 317, 0, 0, 210, 200, 306,
  0, 300, 229, 200, 0, 0, 414, 427, 302, 0, 304, 315, 311, 0, 0, 421, 438, 501, 0, 532, 420, 423,
  0, 0, 211, 212, 308, 0, 321, 0, 214, 222, 197, 0, 194, 325, 300, 0, 0, 305, 335, 413, 0, 423,
  206, 210, 0, 214, 0, 220, 307, 309, 0, 411, 0, 413, 319, 306, 0, 0, 195, 217, 297, 0, 297, 523,
  492, 0, 0, 449, 410, 407, 0, 411, 308, 315, 0, 0, 321, 301, 424, 0, 403, 503, 508, 0, 0, 403,
  399, 521, 0, 509, 624, 600, 0, 0, 533, 506, 399, 0, 469, 208, 212, 0, 210, 0, 220, 310, 316, 0,
  0, 446, 404, 313, 0, 346, 207, 217, 0, 0, 310, 305, 395, 0, 407, 333, 302, 0, 0, 414, 403, 524,
  0, 504, 309, 314, 0, 0, 429, 413, 299, 0, 302, 209, 200, 0, 0, 322, 306, 403, 0, 429, 307, 309,
  0, 0, 205, 212, 313, 0, 303, 223, 222, 0, 0, 238, 208, 216, 0, 203, 301, 297, 0, 0, 204, 200,
  207, 201, 0, 0, 299, 310, 321, 0, 303, 397, 427, 0, 225, 0, 219, 303, 304, 0, 0, 203, 209, 231,
  199, 0, 222, 214, 0, 0, 313, 320, 204, 211, 0, 0, 306, 295, 406, 0, 402, 490, 524, 0, 0, 421,
  418, 440, 0, 427, 308, 309, 0, 0, 223, 210, 365, 0, 311, 303, 315, 0, 0, 415, 430, 318, 0, 314,
  207, 221, 0, 0, 304, 314, 206, 0, 205, 207, 207, 0]

theorem paths_eq : openPaths subDepth (top 19) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 19) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 32 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 38 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 39 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 79 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 87 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 88 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 91 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 92 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 93 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 95 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 97 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 104 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 105 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 106 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 109 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 110 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 111 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 113 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 114 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 115 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 118 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 119 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 120 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 122 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 124 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 129 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 133 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 134 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 137 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 142 := forall_lt_chunk a54 (by decide +kernel)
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
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 171 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 180 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 183 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 208 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 219 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 223 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 227 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 232 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 234 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 236 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 237 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 238 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 241 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 242 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 243 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 245 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 247 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 252 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 255 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 259 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 263 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 268 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 270 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 274 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 276 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 19) :=
  covered_of_runs (top_valid 19) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part019
