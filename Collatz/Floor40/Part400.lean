import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 400 of 530 (188 runs). -/

namespace Collatz.Floor40.Part400

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 80, 48, 112, 8, 72, 40, 24, 88, 56, 120, 4, 68, 36, 100, 20, 52, 116, 12, 76, 44, 108, 28,
  92, 60, 124, 10, 74, 106, 58, 38, 102, 22, 86, 118, 14, 78, 46, 1, 65, 97, 9, 73, 41, 105, 25,
  89, 57, 5, 69, 37, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51,
  115, 11, 75, 43, 107, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  210, 0, 199, 196, 0, 214, 317, 320, 0, 0, 201, 209, 323, 0, 312, 215, 201, 0, 0, 201, 212, 303,
  302, 0, 0, 208, 196, 411, 0, 409, 313, 299, 0, 0, 308, 306, 206, 0, 208, 412, 406, 0, 0, 317,
  314, 201, 0, 202, 0, 204, 217, 352, 0, 304, 212, 207, 0, 0, 306, 311, 325, 0, 303, 424, 409, 0,
  0, 426, 412, 353, 0, 317, 404, 423, 0, 0, 520, 492, 0, 214, 207, 306, 0, 308, 0, 204, 212, 0,
  225, 208, 210, 0, 250, 293, 305, 0, 0, 409, 403, 305, 0, 307, 0, 298, 316, 336, 0, 310, 222, 278,
  0, 0, 204, 208, 0, 203, 210, 310, 0, 294, 0, 212, 208, 308, 302, 0, 0, 428, 422, 303, 0, 330,
  200, 212, 0, 0, 301, 298, 208, 0, 220, 203, 210, 0, 340, 0, 304, 201, 217, 0, 0, 207, 209, 296,
  315, 0, 0, 224, 201, 402, 0, 401, 299, 320, 0, 0, 502, 514, 434, 0, 420, 416, 423, 0, 0, 320,
  295, 207, 0, 207, 303, 324, 0, 0, 300, 329, 407, 0, 405, 467, 408, 0, 0, 499, 498, 328, 0, 299,
  428, 419, 0, 0, 318, 313, 226, 0, 258, 408, 428, 0, 0, 312, 302, 214, 0, 217, 312, 315, 0, 0,
  309, 322, 411, 0, 414, 0, 210, 231, 316, 0, 313, 212, 204, 0, 0, 423, 404, 329, 0, 294, 407, 411,
  0, 0, 528, 514, 348, 0, 331, 411, 435, 0, 0, 308, 316, 196, 0, 216, 537, 492, 0, 0, 453, 410,
  593, 0, 599, 523, 501, 0, 0, 424, 439, 304, 0, 354, 414, 410, 0, 0, 515, 510]

theorem paths_eq : openPaths subDepth (top 400) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 400) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 27 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 40 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 58 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 64 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 68 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 73 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 138 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 142 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 146 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 151 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 154 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 159 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 161 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 163 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 166 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 167 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 168 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 170 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 172 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 176 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 180 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 184 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 186 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 188 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 189 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 190 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 193 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 194 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 195 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 198 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 199 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 203 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 207 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 208 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 212 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 216 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 220 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 222 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 224 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 227 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 230 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 235 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 236 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 239 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 241 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 244 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 245 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 246 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 249 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 250 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 254 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 258 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 259 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 262 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 263 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 264 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 266 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 267 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 268 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 271 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 272 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 277 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 280 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 281 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 400) :=
  covered_of_runs (top_valid 400) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part400
