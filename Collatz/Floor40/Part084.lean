import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 84 of 530 (188 runs). -/

namespace Collatz.Floor40.Part084

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 80, 48, 112, 8, 40, 104, 68, 36, 100, 20, 2, 34, 98, 18, 82, 50, 114, 10, 74, 42, 122, 6,
  70, 38, 102, 22, 86, 54, 118, 14, 78, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  67, 35, 99, 19, 51, 115, 27, 91, 59, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 202, 198, 327, 0, 306, 308, 298, 0, 0, 308, 297, 400, 0, 418, 216, 209, 0, 209, 0, 206, 311,
  317, 0, 217, 210, 0, 0, 316, 311, 205, 0, 200, 231, 204, 0, 226, 233, 0, 210, 0, 215, 314, 296,
  0, 0, 424, 418, 302, 0, 306, 234, 216, 0, 0, 307, 304, 301, 0, 321, 216, 223, 0, 0, 209, 214,
  212, 199, 0, 0, 307, 294, 400, 0, 453, 315, 313, 0, 0, 217, 206, 438, 0, 396, 507, 510, 0, 0,
  349, 317, 420, 0, 421, 206, 201, 0, 0, 306, 304, 223, 212, 0, 0, 219, 210, 327, 0, 299, 306, 311,
  0, 0, 430, 429, 405, 0, 413, 539, 484, 0, 0, 319, 317, 416, 0, 418, 326, 331, 0, 0, 214, 226,
  421, 0, 408, 326, 287, 0, 0, 591, 589, 506, 0, 513, 423, 424, 0, 0, 502, 500, 456, 0, 405, 517,
  520, 0, 0, 323, 310, 440, 0, 407, 321, 308, 0, 0, 394, 433, 340, 0, 302, 198, 198, 0, 0, 310,
  322, 221, 0, 202, 199, 222, 0, 417, 0, 412, 316, 298, 0, 0, 220, 202, 311, 0, 332, 511, 501, 0,
  0, 427, 411, 418, 0, 421, 308, 305, 0, 0, 319, 325, 222, 0, 207, 418, 423, 0, 0, 316, 289, 218,
  0, 198, 0, 204, 215, 306, 0, 308, 0, 347, 314, 209, 0, 223, 231, 213, 0, 421, 0, 423, 301, 308,
  0, 0, 412, 405, 510, 0, 543, 300, 306, 0, 0, 432, 422, 302, 0, 312, 209, 220, 0, 0, 427, 433,
  297, 0, 299, 222, 204, 0, 0, 327, 297, 222, 0, 208, 314, 321, 0, 197, 0, 231]

theorem paths_eq : openPaths subDepth (top 84) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 84) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 42 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 46 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 50 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 55 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 65 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 70 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 72 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 74 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 76 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 81 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 83 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 84 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 85 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 88 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 90 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 103 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 107 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 109 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 117 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 118 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 121 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 123 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 125 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 127 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 132 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 134 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 136 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 139 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 140 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 141 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 143 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 144 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 145 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 148 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 149 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 150 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 152 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 153 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 154 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 157 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 159 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 161 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 163 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 167 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 170 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 175 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 177 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 181 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 185 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 187 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 192 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 195 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 196 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 199 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 200 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 201 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 205 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 213 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 218 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 223 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 227 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 234 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 237 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 239 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 241 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 245 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 246 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 248 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 249 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 253 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 254 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 263 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 266 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 271 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 273 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 84) :=
  covered_of_runs (top_valid 84) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part084
