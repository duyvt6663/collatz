import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 284 of 530 (188 runs). -/

namespace Collatz.Floor40.Part284

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 106, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 41, 89, 57, 121, 5, 69, 37, 101,
  21, 85, 53, 117, 13, 77, 45, 109, 29, 61, 125, 67, 19, 83, 115, 23, 87, 55, 47, 111, 31, 95, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  198, 214, 0, 0, 305, 309, 316, 0, 310, 422, 409, 0, 0, 412, 429, 315, 0, 313, 416, 408, 0, 0,
  514, 504, 506, 0, 524, 403, 405, 0, 0, 409, 402, 326, 0, 318, 503, 530, 0, 0, 409, 437, 635, 0,
  586, 526, 486, 0, 0, 226, 206, 325, 0, 319, 0, 198, 212, 201, 0, 209, 313, 302, 0, 0, 307, 294,
  412, 0, 406, 427, 420, 0, 0, 509, 515, 308, 0, 334, 419, 405, 0, 0, 351, 312, 213, 0, 229, 390,
  424, 0, 0, 303, 315, 209, 212, 0, 0, 316, 333, 207, 0, 216, 309, 327, 0, 0, 407, 406, 313, 0,
  318, 209, 235, 0, 0, 216, 216, 328, 0, 311, 0, 210, 220, 436, 412, 0, 0, 307, 293, 210, 0, 193,
  305, 326, 0, 0, 547, 505, 422, 0, 418, 418, 431, 0, 0, 311, 298, 304, 0, 306, 220, 205, 0, 0,
  210, 195, 327, 329, 0, 0, 203, 226, 412, 0, 408, 302, 332, 0, 0, 306, 327, 399, 0, 398, 299, 343,
  0, 0, 217, 206, 309, 0, 304, 217, 204, 0, 0, 205, 200, 201, 0, 210, 210, 0, 218, 310, 294, 0, 0,
  209, 202, 514, 0, 495, 438, 408, 0, 0, 424, 430, 296, 0, 306, 205, 214, 0, 0, 320, 310, 332, 0,
  298, 405, 414, 0, 0, 292, 307, 206, 0, 209, 418, 430, 0, 0, 304, 301, 203, 0, 214, 0, 201, 212,
  318, 0, 307, 0, 205, 211, 0, 210, 218, 332, 0, 310, 0, 207, 201, 295, 0, 298, 209, 203, 0, 0,
  227, 198, 200, 0, 191, 304, 318, 0, 0, 421, 420, 321, 0, 318, 0, 300, 299]

theorem paths_eq : openPaths subDepth (top 284) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 284) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 19 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 22 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 23 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 24 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 27 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 28 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 31 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 32 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 35 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 36 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 37 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 40 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 41 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 42 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 44 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 45 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 46 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 50 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 53 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 57 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 61 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 65 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 68 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 69 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 70 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 73 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 74 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 75 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 78 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 79 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 83 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 87 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 88 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 97 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 99 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 103 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 107 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 110 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 115 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 119 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 123 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 124 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 128 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 132 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 136 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 137 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 138 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 140 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 141 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 142 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 146 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 149 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 154 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 157 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 164 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 166 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 170 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 173 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 180 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 183 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 188 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 192 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 196 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 201 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 203 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 204 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 205 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 208 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 209 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 212 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 217 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 219 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 222 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 223 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 227 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 231 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 232 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 241 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 245 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 250 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 254 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 258 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 261 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 266 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 270 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 274 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 278 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 281 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 284) :=
  covered_of_runs (top_valid 284) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part284
