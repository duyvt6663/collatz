import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 39 of 530 (184 runs). -/

namespace Collatz.Floor40.Part039

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76,
  44, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 22, 86, 54, 118,
  14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 81, 49, 113, 25, 89, 121, 3, 67, 35, 99, 19, 83,
  115, 107, 27, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  437, 427, 0, 0, 302, 303, 216, 0, 203, 300, 320, 0, 0, 213, 209, 315, 0, 313, 0, 211, 212, 312,
  0, 303, 417, 430, 0, 0, 333, 301, 208, 0, 217, 409, 442, 0, 0, 509, 497, 325, 0, 312, 419, 421,
  0, 0, 204, 203, 217, 216, 0, 0, 300, 312, 426, 0, 396, 318, 298, 0, 0, 215, 210, 356, 0, 300,
  328, 299, 0, 0, 208, 197, 213, 0, 200, 334, 0, 292, 204, 213, 0, 0, 429, 409, 306, 0, 309, 296,
  308, 0, 0, 410, 416, 516, 0, 512, 421, 420, 0, 0, 427, 419, 514, 0, 489, 308, 310, 0, 0, 406,
  421, 402, 0, 404, 507, 503, 0, 0, 501, 508, 593, 0, 607, 311, 321, 0, 0, 208, 214, 214, 0, 215,
  0, 320, 296, 210, 0, 207, 421, 424, 0, 0, 315, 313, 538, 0, 493, 418, 422, 0, 0, 400, 431, 295,
  0, 318, 202, 205, 0, 0, 306, 310, 325, 0, 338, 397, 431, 0, 0, 222, 210, 332, 0, 332, 320, 329,
  0, 0, 406, 429, 223, 213, 0, 0, 320, 304, 206, 0, 198, 0, 195, 220, 294, 0, 325, 0, 212, 218,
  413, 407, 0, 0, 308, 320, 209, 0, 212, 330, 302, 0, 0, 197, 195, 303, 0, 313, 0, 207, 199, 200,
  0, 223, 219, 200, 0, 201, 0, 221, 314, 301, 0, 0, 423, 403, 506, 0, 519, 322, 310, 0, 0, 442,
  415, 296, 0, 298, 226, 209, 0, 0, 424, 406, 317, 0, 298, 210, 208, 0, 0, 300, 303, 298, 0, 317,
  408, 417, 0, 197, 0, 239, 310, 307, 0, 0, 198, 226]

theorem paths_eq : openPaths subDepth (top 39) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 39) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 1 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 5 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 21 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 29 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 37 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 38 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 39 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 52 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 58 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 70 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 86 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 88 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 93 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 95 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 96 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 97 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 100 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 101 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 102 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 104 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 106 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 110 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 111 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 113 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 114 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 115 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 118 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 119 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 120 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 122 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 123 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 127 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 131 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 134 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 138 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 139 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 143 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 144 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 146 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 147 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 148 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 151 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 152 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 155 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 160 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 162 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 165 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 166 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 170 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 173 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 175 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 179 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 181 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 185 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 190 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 194 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 198 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 199 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 203 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 207 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 211 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 215 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 219 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 223 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 228 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 232 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 234 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 237 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 241 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 245 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 251 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 254 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 259 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 261 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 264 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 265 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 269 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 271 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 276 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 39) :=
  covered_of_runs (top_valid 39) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part039
