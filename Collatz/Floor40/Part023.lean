import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 23 of 530 (188 runs). -/

namespace Collatz.Floor40.Part023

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
  207, 0, 235, 314, 309, 0, 0, 323, 320, 399, 0, 400, 0, 216, 229, 291, 0, 313, 206, 231, 0, 0,
  311, 305, 244, 0, 201, 425, 420, 0, 0, 317, 322, 313, 0, 312, 402, 389, 0, 0, 495, 504, 411, 0,
  407, 211, 207, 0, 0, 309, 325, 206, 216, 0, 0, 219, 204, 310, 0, 318, 301, 320, 0, 0, 416, 421,
  215, 0, 212, 0, 194, 207, 295, 0, 316, 0, 393, 417, 306, 0, 322, 206, 215, 0, 0, 311, 306, 504,
  0, 510, 415, 443, 0, 0, 404, 400, 311, 0, 312, 320, 329, 0, 0, 421, 420, 527, 0, 504, 418, 432,
  0, 0, 548, 500, 615, 0, 601, 503, 514, 0, 0, 417, 420, 219, 0, 203, 0, 207, 214, 306, 0, 332,
  426, 413, 0, 0, 302, 307, 214, 0, 216, 327, 325, 0, 0, 395, 407, 307, 0, 297, 451, 408, 0, 0,
  511, 547, 311, 0, 325, 440, 427, 0, 0, 308, 324, 200, 0, 199, 300, 299, 0, 0, 431, 419, 305, 0,
  321, 0, 308, 304, 209, 0, 223, 0, 224, 211, 308, 0, 318, 218, 210, 0, 0, 221, 199, 238, 0, 203,
  0, 219, 219, 300, 0, 331, 204, 0, 241, 295, 298, 0, 0, 311, 313, 452, 0, 407, 0, 208, 217, 293,
  0, 309, 204, 216, 0, 214, 0, 223, 224, 0, 212, 309, 358, 0, 217, 0, 218, 305, 332, 0, 0, 389,
  410, 500, 0, 491, 418, 407, 0, 0, 432, 413, 313, 0, 299, 214, 214, 0, 0, 293, 329, 322, 0, 299,
  416, 437, 0, 0, 317, 306, 215, 0, 225, 305, 313, 0, 0, 197, 199, 209, 0, 200]

theorem paths_eq : openPaths subDepth (top 23) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 23) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 32 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 37 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 40 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 72 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 87 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 89 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 90 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 91 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 94 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 95 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 98 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 100 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 104 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 105 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 107 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 108 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 109 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 112 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 113 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 114 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 116 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 117 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 118 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 121 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 122 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 125 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 129 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 132 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 133 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 137 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 141 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 145 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 146 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 149 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 151 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 154 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 155 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 156 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 159 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 160 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 164 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 168 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 173 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 176 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 179 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 184 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 193 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 197 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 201 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 204 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 212 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 215 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 218 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 225 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 230 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 232 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 237 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 241 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 243 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 245 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 246 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 247 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 250 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 251 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 254 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 259 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 261 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 264 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 265 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 273 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 277 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 281 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 23) :=
  covered_of_runs (top_valid 23) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part023
