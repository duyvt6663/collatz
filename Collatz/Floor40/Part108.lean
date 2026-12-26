import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 108 of 530 (188 runs). -/

namespace Collatz.Floor40.Part108

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 56, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 28, 92,
  60, 124, 2, 34, 98, 82, 70, 38, 102, 14, 46, 110, 62, 126, 1, 65, 33, 97, 81, 49, 113, 25, 89,
  121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 3, 67, 35, 99, 19, 83, 115,
  11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  211, 207, 0, 0, 328, 296, 211, 0, 205, 318, 303, 0, 0, 419, 403, 334, 0, 303, 220, 196, 0, 0,
  195, 203, 292, 0, 314, 0, 205, 215, 0, 201, 200, 413, 394, 0, 0, 304, 296, 226, 0, 205, 321, 298,
  0, 0, 518, 509, 403, 0, 401, 409, 425, 0, 0, 314, 302, 314, 0, 302, 206, 207, 0, 0, 207, 215,
  308, 313, 0, 0, 204, 203, 429, 0, 410, 305, 316, 0, 0, 196, 227, 208, 208, 0, 0, 309, 320, 225,
  203, 0, 210, 207, 0, 0, 305, 295, 217, 0, 220, 0, 310, 310, 421, 416, 0, 0, 305, 310, 0, 204,
  203, 296, 0, 301, 213, 211, 0, 0, 328, 322, 333, 0, 317, 418, 403, 0, 200, 0, 201, 324, 325, 0,
  0, 225, 216, 198, 207, 0, 0, 320, 322, 229, 211, 0, 0, 309, 313, 440, 0, 421, 481, 533, 0, 0,
  412, 425, 400, 0, 424, 311, 313, 0, 0, 221, 209, 304, 0, 293, 307, 304, 0, 0, 401, 410, 302, 0,
  312, 226, 200, 0, 0, 295, 303, 213, 0, 205, 201, 246, 0, 414, 0, 421, 320, 328, 0, 0, 212, 207,
  308, 0, 310, 202, 211, 0, 0, 314, 298, 219, 204, 0, 0, 309, 293, 409, 0, 413, 303, 311, 0, 0,
  206, 207, 411, 0, 418, 524, 506, 0, 0, 321, 306, 421, 0, 409, 503, 508, 0, 0, 607, 616, 480, 0,
  551, 458, 397, 0, 0, 496, 515, 465, 0, 412, 434, 429, 0, 0, 307, 318, 227, 0, 216, 299, 321, 0,
  0, 324, 311, 395, 0, 451, 408, 428, 0, 0, 307, 300, 424, 0, 408, 546, 529, 0]

theorem paths_eq : openPaths subDepth (top 108) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 108) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 31 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 48 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 64 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 72 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 95 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 100 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 103 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 111 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 128 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 130 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 135 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 140 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 145 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 147 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 149 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 150 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 151 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 154 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 155 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 156 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 158 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 160 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 165 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 168 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 172 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 173 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 176 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 181 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 183 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 187 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 191 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 193 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 198 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 201 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 206 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 211 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 213 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 215 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 217 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 222 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 224 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 225 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 226 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 229 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 231 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 233 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 234 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 235 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 238 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 239 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 240 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 242 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 243 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 244 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 247 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 248 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 249 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 251 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 252 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 253 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 257 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 261 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 265 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 267 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 269 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 270 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 271 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 278 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 279 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 280 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 108) :=
  covered_of_runs (top_valid 108) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part108
