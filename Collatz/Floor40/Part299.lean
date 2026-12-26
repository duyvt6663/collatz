import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 299 of 530 (188 runs). -/

namespace Collatz.Floor40.Part299

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  64, 32, 96, 16, 8, 72, 40, 104, 24, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28,
  92, 60, 124, 42, 90, 58, 122, 6, 70, 102, 22, 86, 30, 62, 126, 81, 49, 113, 9, 73, 41, 25, 89,
  57, 121, 5, 69, 37, 101, 21, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83,
  51, 115, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  215, 212, 0, 0, 304, 303, 207, 0, 201, 210, 203, 0, 0, 312, 295, 210, 0, 205, 423, 435, 0, 0,
  311, 300, 222, 0, 210, 0, 210, 206, 332, 0, 301, 208, 218, 0, 226, 0, 216, 299, 294, 0, 0, 405,
  411, 314, 0, 301, 215, 219, 0, 0, 330, 327, 412, 0, 427, 308, 344, 0, 0, 418, 412, 513, 0, 509,
  302, 304, 0, 0, 421, 436, 347, 0, 315, 208, 195, 0, 202, 0, 201, 201, 0, 200, 311, 323, 0, 0,
  207, 215, 396, 0, 413, 313, 306, 0, 340, 0, 303, 220, 205, 0, 0, 321, 314, 208, 0, 205, 0, 216,
  210, 314, 0, 297, 212, 0, 202, 312, 296, 0, 0, 213, 213, 302, 0, 332, 208, 206, 0, 0, 206, 205,
  306, 302, 0, 0, 207, 212, 403, 0, 412, 299, 318, 0, 0, 310, 297, 209, 0, 220, 403, 418, 0, 0,
  323, 297, 212, 0, 206, 0, 200, 203, 342, 0, 320, 202, 214, 0, 0, 334, 317, 322, 0, 307, 436, 401,
  0, 0, 421, 420, 306, 0, 299, 404, 422, 0, 0, 506, 504, 320, 0, 304, 206, 234, 0, 0, 419, 403,
  292, 0, 304, 296, 306, 0, 0, 406, 409, 503, 0, 525, 417, 411, 0, 228, 0, 209, 297, 313, 0, 0,
  205, 214, 323, 0, 325, 399, 400, 0, 0, 319, 309, 200, 0, 214, 309, 322, 0, 0, 408, 408, 314, 0,
  307, 200, 225, 0, 0, 398, 412, 505, 0, 497, 328, 308, 0, 0, 417, 418, 413, 0, 409, 331, 298, 0,
  0, 401, 431, 506, 0, 511, 589, 613, 0, 0, 499, 514, 408, 0, 404, 523, 520, 0]

theorem paths_eq : openPaths subDepth (top 299) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 299) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 14 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 18 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 32 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 36 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 40 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 44 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 47 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 52 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 54 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 66 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 70 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 78 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 83 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 85 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 90 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 94 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 98 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 103 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 113 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 117 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 121 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 125 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 130 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 133 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 138 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 140 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 142 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 146 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 150 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 151 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 155 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 160 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 164 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 169 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 171 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 174 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 175 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 178 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 179 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 182 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 184 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 187 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 188 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 189 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 192 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 196 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 197 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 200 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 202 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 206 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 207 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 209 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 210 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 211 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 215 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 217 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 222 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 225 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 229 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 231 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 235 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 239 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 242 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 247 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 248 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 249 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 251 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 252 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 256 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 257 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 258 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 260 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 262 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 266 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 267 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 269 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 270 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 271 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 274 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 275 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 276 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 278 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 279 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 280 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 299) :=
  covered_of_runs (top_valid 299) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part299
