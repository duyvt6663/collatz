import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 212 of 530 (188 runs). -/

namespace Collatz.Floor40.Part212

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
  0, 212, 216, 0, 211, 219, 315, 0, 334, 208, 220, 0, 0, 342, 320, 223, 0, 240, 213, 217, 0, 308,
  0, 317, 227, 228, 0, 0, 417, 418, 303, 0, 297, 303, 315, 0, 0, 211, 258, 403, 0, 418, 311, 300,
  0, 0, 212, 208, 231, 201, 0, 0, 314, 318, 225, 0, 214, 320, 332, 0, 0, 304, 339, 417, 0, 440,
  406, 422, 0, 0, 300, 309, 404, 0, 421, 496, 508, 0, 212, 208, 0, 0, 302, 340, 199, 213, 0, 214,
  218, 0, 0, 220, 231, 320, 0, 317, 406, 441, 0, 0, 314, 321, 306, 339, 0, 0, 300, 308, 209, 0,
  211, 200, 210, 0, 210, 204, 0, 0, 306, 307, 205, 204, 0, 336, 0, 301, 425, 420, 0, 0, 300, 291,
  213, 0, 203, 301, 299, 0, 0, 215, 208, 211, 0, 206, 0, 311, 318, 206, 0, 204, 215, 210, 0, 303,
  0, 307, 213, 219, 0, 0, 408, 408, 318, 0, 315, 535, 528, 0, 0, 410, 411, 412, 0, 434, 303, 306,
  0, 0, 208, 200, 307, 0, 316, 311, 304, 0, 0, 409, 411, 409, 0, 393, 490, 496, 0, 0, 308, 303,
  432, 0, 408, 318, 324, 0, 0, 211, 207, 419, 0, 428, 319, 304, 0, 0, 194, 201, 313, 0, 312, 302,
  291, 0, 0, 399, 398, 240, 203, 0, 0, 305, 315, 207, 0, 209, 409, 402, 0, 0, 320, 304, 408, 0,
  395, 530, 488, 0, 0, 316, 296, 399, 0, 408, 315, 301, 0, 0, 203, 220, 514, 0, 512, 422, 412, 0,
  0, 581, 593, 532, 0, 527, 411, 407, 0, 0, 316, 296, 409, 0, 450, 512, 495, 0]

theorem paths_eq : openPaths subDepth (top 212) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 212) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 28 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 34 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 39 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 43 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 48 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 65 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 66 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 74 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 75 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 95 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 101 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 126 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 135 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 143 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 146 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 150 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 155 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 160 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 161 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 164 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 165 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 166 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 169 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 170 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 173 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 175 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 180 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 183 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 187 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 188 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 189 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 191 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 192 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 193 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 196 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 198 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 200 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 202 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 207 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 209 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 211 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 216 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 219 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 223 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 225 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 230 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 234 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 235 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 239 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 242 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 243 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 244 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 247 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 249 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 251 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 253 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 258 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 260 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 261 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 262 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 265 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 266 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 267 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 269 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 270 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 271 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 278 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 279 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 280 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 212) :=
  covered_of_runs (top_valid 212) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part212
