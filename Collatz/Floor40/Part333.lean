import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 333 of 530 (188 runs). -/

namespace Collatz.Floor40.Part333

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 48, 112, 8, 72, 40, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 108, 28, 92,
  60, 124, 66, 34, 98, 18, 6, 38, 102, 78, 46, 110, 62, 126, 1, 65, 33, 97, 17, 49, 113, 25, 89,
  57, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 125, 3, 67, 35, 99, 19, 83, 51, 11,
  75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  195, 0, 211, 0, 220, 208, 299, 0, 303, 406, 440, 0, 0, 315, 332, 220, 0, 223, 309, 308, 0, 0,
  322, 305, 212, 0, 203, 223, 227, 0, 207, 0, 210, 298, 307, 0, 0, 406, 406, 313, 0, 306, 223, 210,
  0, 0, 412, 416, 507, 0, 505, 320, 319, 0, 0, 412, 410, 196, 0, 219, 302, 301, 0, 199, 0, 203,
  197, 212, 0, 0, 310, 315, 303, 0, 313, 404, 446, 0, 223, 0, 235, 297, 310, 0, 0, 224, 223, 205,
  0, 230, 197, 0, 199, 0, 205, 211, 300, 0, 311, 314, 0, 314, 306, 305, 0, 0, 410, 435, 0, 289,
  311, 224, 0, 204, 310, 317, 0, 0, 204, 202, 410, 0, 412, 314, 308, 0, 0, 207, 205, 204, 206, 0,
  0, 298, 305, 294, 309, 0, 0, 198, 213, 219, 0, 207, 0, 411, 398, 302, 0, 290, 431, 434, 0, 0,
  539, 545, 323, 0, 310, 407, 398, 0, 0, 322, 296, 198, 0, 202, 419, 406, 0, 0, 305, 315, 200, 0,
  206, 347, 310, 0, 0, 206, 213, 324, 0, 314, 0, 209, 225, 316, 0, 302, 393, 405, 0, 0, 307, 296,
  204, 0, 201, 315, 320, 0, 0, 200, 223, 194, 0, 226, 0, 408, 420, 302, 0, 309, 206, 211, 0, 0,
  316, 311, 507, 0, 522, 399, 418, 0, 0, 417, 434, 300, 0, 314, 590, 589, 0, 0, 544, 501, 431, 0,
  413, 503, 538, 0, 0, 398, 407, 499, 0, 514, 297, 298, 0, 0, 400, 414, 295, 0, 304, 210, 210, 0,
  0, 422, 396, 294, 0, 320, 303, 307, 0, 0, 423, 428, 529, 0, 513, 417, 417, 0]

theorem paths_eq : openPaths subDepth (top 333) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 333) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 48 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 120 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 122 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 124 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 129 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 134 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 136 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 141 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 145 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 146 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 149 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 151 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 154 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 155 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 156 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 159 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 160 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 164 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 168 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 169 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 173 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 177 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 181 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 185 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 189 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 192 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 196 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 198 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 202 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 207 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 211 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 212 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 215 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 220 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 222 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 224 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 225 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 226 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 229 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 230 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 233 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 234 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 235 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 238 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 239 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 240 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 242 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 243 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 244 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 247 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 248 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 249 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 251 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 252 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 256 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 257 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 260 := forall_lt_chunk a92 (by decide +kernel)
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

theorem covered : SubtreeCovered bound (top 333) :=
  covered_of_runs (top_valid 333) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part333
