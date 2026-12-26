import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 308 of 530 (188 runs). -/

namespace Collatz.Floor40.Part308

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 100, 20, 84, 52, 116, 12, 44,
  108, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 65, 33, 17, 81, 89, 57, 121, 101, 21, 53, 117, 3, 67,
  35, 99, 83, 51, 115, 75, 27, 91, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95,
  63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 218, 216, 310, 0, 312, 301, 309, 0, 0, 410, 421, 219, 209, 0, 0, 338, 326, 200, 0, 202, 307,
  299, 0, 0, 213, 197, 418, 0, 428, 303, 306, 0, 0, 312, 296, 403, 0, 443, 530, 506, 0, 0, 438,
  410, 206, 0, 216, 342, 303, 0, 205, 0, 212, 219, 215, 0, 0, 317, 331, 310, 0, 305, 413, 420, 0,
  0, 206, 217, 216, 208, 0, 0, 312, 308, 425, 412, 0, 0, 295, 295, 203, 0, 206, 319, 293, 0, 0,
  498, 516, 402, 0, 403, 416, 431, 0, 0, 300, 323, 336, 0, 311, 428, 420, 0, 0, 487, 495, 427, 0,
  399, 506, 501, 0, 0, 594, 605, 500, 0, 531, 417, 415, 0, 0, 208, 233, 210, 197, 0, 0, 324, 328,
  415, 0, 413, 315, 301, 0, 0, 222, 208, 346, 0, 308, 408, 421, 0, 0, 308, 300, 418, 0, 408, 511,
  498, 0, 0, 324, 319, 417, 0, 424, 306, 324, 0, 0, 210, 204, 323, 0, 324, 423, 405, 0, 0, 307,
  324, 314, 302, 0, 0, 201, 203, 230, 223, 0, 0, 330, 309, 211, 0, 208, 202, 205, 0, 0, 199, 203,
  198, 226, 0, 0, 306, 316, 0, 209, 219, 301, 0, 299, 324, 334, 0, 0, 397, 417, 205, 216, 0, 0,
  309, 302, 219, 0, 210, 0, 220, 212, 0, 206, 210, 363, 0, 324, 0, 208, 229, 316, 0, 304, 436, 409,
  0, 0, 537, 514, 405, 0, 403, 413, 406, 0, 0, 301, 308, 208, 0, 210, 318, 317, 0, 0, 307, 320,
  414, 0, 425, 301, 302, 0, 0, 211, 228, 295, 0, 347, 203, 204, 0, 0, 207, 196]

theorem paths_eq : openPaths subDepth (top 308) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 308) paths groups i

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
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 49 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 84 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 88 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 89 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 90 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 92 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 93 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 94 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 98 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 101 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 103 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 106 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 107 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 108 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 110 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 111 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 112 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 115 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 116 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 117 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 119 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 120 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 121 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 130 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 132 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 134 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 136 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 141 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 144 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 145 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 149 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 152 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 153 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 154 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 157 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 159 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 161 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 163 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 168 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 171 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 172 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 176 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 178 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 183 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 197 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 202 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 205 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 209 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 211 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 215 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 217 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 226 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 230 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 233 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 237 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 240 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 241 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 244 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 245 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 246 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 248 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 249 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 254 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 258 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 264 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 266 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 268 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 273 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 281 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 282 := forall_lt_chunk a102 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 308) :=
  covered_of_runs (top_valid 308) paths_eq (by decide) (by decide)
    (fun i hi => a103 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part308
