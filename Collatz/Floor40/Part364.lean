import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 364 of 530 (184 runs). -/

namespace Collatz.Floor40.Part364

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 8, 72, 40, 104, 88, 56, 120, 68, 36, 100, 20, 84, 52, 116, 12, 76, 44, 108, 28, 92,
  60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 5, 69, 37, 21, 85, 53, 117, 77, 45, 109, 3, 67, 35,
  99, 19, 83, 51, 11, 75, 43, 107, 27, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79, 111, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 201, 208, 211, 206, 0, 0, 302, 294, 200, 211, 0, 0, 295, 309, 300, 0, 301, 418, 397, 0, 218,
  0, 216, 300, 303, 0, 0, 218, 208, 214, 223, 0, 0, 313, 339, 218, 0, 207, 304, 305, 0, 0, 435,
  411, 310, 0, 307, 205, 208, 0, 0, 323, 309, 405, 0, 417, 508, 532, 0, 0, 411, 413, 408, 0, 451,
  300, 309, 0, 0, 205, 197, 299, 0, 296, 412, 399, 0, 0, 292, 306, 399, 0, 407, 523, 508, 0, 0,
  325, 304, 410, 0, 410, 313, 313, 0, 0, 226, 212, 408, 0, 444, 308, 306, 0, 0, 209, 203, 310, 0,
  303, 197, 206, 0, 0, 327, 298, 226, 203, 0, 0, 489, 496, 409, 0, 412, 401, 404, 0, 0, 306, 306,
  224, 0, 197, 311, 305, 0, 0, 321, 305, 429, 0, 418, 499, 508, 0, 0, 579, 603, 515, 0, 506, 413,
  410, 0, 0, 516, 510, 406, 0, 403, 414, 406, 0, 0, 298, 301, 306, 317, 0, 0, 212, 205, 209, 0,
  206, 0, 357, 360, 227, 0, 243, 402, 407, 0, 0, 323, 295, 195, 205, 0, 0, 314, 313, 213, 0, 194,
  0, 328, 349, 404, 0, 417, 308, 300, 0, 0, 207, 215, 308, 0, 295, 217, 199, 0, 0, 211, 211, 410,
  438, 0, 0, 309, 309, 204, 0, 208, 318, 295, 0, 0, 494, 506, 412, 0, 410, 392, 410, 0, 0, 315,
  302, 198, 203, 0, 0, 315, 303, 205, 0, 201, 314, 303, 0, 0, 418, 410, 315, 0, 325, 218, 203, 0,
  0, 194, 211, 319, 0, 306, 0, 200, 194, 0, 208, 208]

theorem paths_eq : openPaths subDepth (top 364) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 364) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 25 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 52 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 56 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 57 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 58 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 61 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 65 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 67 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 72 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 75 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 76 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 80 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 83 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 84 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 85 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 88 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 90 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 92 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 94 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 99 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 101 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 103 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 108 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 111 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 116 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 122 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 123 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 125 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 126 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 127 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 131 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 135 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 139 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 141 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 143 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 144 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 145 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 148 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 149 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 150 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 152 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 153 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 154 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 157 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 158 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 159 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 161 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 162 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 163 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 167 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 169 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 174 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 179 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 182 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 184 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 188 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 193 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 195 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 200 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 203 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 205 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 210 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 213 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 218 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 220 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 224 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 228 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 232 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 234 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 237 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 238 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 247 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 249 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 260 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 265 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 364) :=
  covered_of_runs (top_valid 364) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part364
