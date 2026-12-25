import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 140 of 530 (188 runs). -/

namespace Collatz.Floor40.Part140

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 48, 112, 8, 72, 40, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 108, 28, 92, 60,
  124, 2, 66, 34, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 17, 81, 49, 21, 85, 117, 45, 109, 29, 93, 61, 3, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 91, 59, 123, 103, 23, 55, 119, 15, 79, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  207, 0, 250, 0, 219, 212, 326, 0, 316, 394, 413, 0, 0, 312, 304, 200, 0, 211, 313, 307, 0, 0,
  301, 320, 197, 0, 215, 213, 212, 0, 311, 321, 0, 0, 420, 422, 304, 0, 291, 212, 204, 0, 0, 430,
  406, 497, 0, 523, 307, 299, 0, 0, 411, 420, 220, 0, 206, 315, 335, 0, 208, 0, 200, 236, 210, 0,
  0, 310, 301, 316, 0, 295, 471, 397, 0, 0, 328, 301, 210, 0, 204, 226, 209, 0, 305, 0, 328, 202,
  228, 0, 0, 419, 400, 332, 0, 307, 507, 495, 0, 0, 448, 411, 393, 0, 413, 319, 324, 0, 0, 209,
  198, 327, 0, 296, 305, 316, 0, 0, 409, 426, 410, 0, 410, 499, 511, 0, 0, 311, 311, 407, 0, 408,
  409, 403, 0, 0, 507, 490, 505, 0, 513, 606, 601, 0, 0, 321, 328, 409, 0, 414, 509, 511, 0, 0,
  440, 431, 400, 0, 412, 300, 313, 0, 0, 206, 205, 309, 0, 322, 211, 215, 0, 0, 315, 314, 207, 0,
  218, 219, 206, 0, 216, 0, 219, 311, 325, 0, 220, 0, 212, 302, 0, 308, 235, 216, 0, 0, 312, 306,
  407, 0, 414, 333, 302, 0, 392, 0, 446, 492, 515, 0, 0, 299, 304, 433, 0, 421, 305, 330, 0, 0,
  202, 212, 394, 0, 402, 298, 290, 0, 0, 195, 200, 325, 0, 319, 295, 312, 0, 0, 408, 404, 200, 199,
  0, 0, 320, 332, 201, 0, 205, 216, 208, 0, 0, 274, 206, 203, 200, 0, 0, 298, 311, 207, 0, 199,
  302, 326, 0, 203, 0, 200, 212, 226, 0, 0, 302, 309, 314, 0, 311, 414, 408, 0]

theorem paths_eq : openPaths subDepth (top 140) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 140) paths groups i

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
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 45 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 47 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 48 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 52 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 53 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 63 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 77 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 81 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 91 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 96 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 97 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 100 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 101 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 102 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 104 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 106 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 111 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 114 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 118 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 119 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 120 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 122 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 123 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 124 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 127 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 129 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 131 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 132 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 133 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 136 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 137 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 138 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 140 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 141 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 142 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 145 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 147 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 149 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 150 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 151 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 154 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 155 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 156 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 158 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 160 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 165 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 168 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 173 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 177 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 182 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 184 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 189 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 192 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 197 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 200 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 202 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 206 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 207 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 208 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 211 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 213 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 215 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 217 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 222 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 225 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 230 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 233 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 235 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 239 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 241 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 245 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 249 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 254 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 259 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 261 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 265 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 280 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 140) :=
  covered_of_runs (top_valid 140) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part140
