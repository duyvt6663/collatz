import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 194 of 530 (188 runs). -/

namespace Collatz.Floor40.Part194

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 72, 40, 104, 24, 88, 56, 120, 4, 36, 100, 84, 12, 76, 44, 108,
  92, 60, 124, 2, 66, 98, 10, 74, 42, 26, 90, 110, 30, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 89, 57, 121, 21, 53, 117, 13, 77, 109, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51,
  115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  346, 0, 320, 205, 207, 0, 0, 413, 421, 301, 0, 296, 287, 293, 0, 0, 421, 409, 537, 0, 529, 402,
  401, 0, 224, 0, 202, 303, 316, 0, 0, 209, 199, 301, 0, 313, 448, 401, 0, 0, 321, 319, 210, 0,
  223, 199, 222, 0, 217, 0, 204, 306, 319, 0, 198, 0, 243, 210, 0, 199, 314, 299, 0, 0, 310, 308,
  405, 0, 395, 0, 204, 204, 313, 0, 315, 228, 216, 0, 0, 218, 223, 314, 0, 303, 0, 209, 215, 305,
  316, 0, 0, 399, 430, 320, 0, 317, 0, 313, 314, 220, 0, 206, 0, 212, 228, 221, 0, 209, 0, 196,
  202, 328, 0, 310, 407, 413, 0, 0, 493, 532, 328, 0, 299, 412, 403, 0, 0, 314, 313, 222, 0, 205,
  457, 397, 0, 0, 304, 309, 219, 0, 227, 296, 312, 0, 0, 310, 299, 420, 0, 420, 0, 218, 213, 329,
  0, 308, 207, 205, 0, 198, 0, 210, 0, 216, 203, 296, 0, 305, 200, 220, 0, 0, 310, 315, 203, 201,
  0, 0, 212, 196, 333, 0, 321, 300, 304, 0, 0, 436, 430, 419, 0, 405, 506, 539, 0, 0, 492, 520,
  584, 0, 585, 306, 295, 0, 0, 437, 401, 497, 0, 511, 415, 414, 0, 0, 408, 395, 310, 0, 306, 196,
  224, 0, 0, 324, 302, 490, 0, 516, 438, 419, 0, 0, 464, 419, 304, 0, 359, 200, 198, 0, 0, 309,
  316, 319, 0, 301, 401, 420, 0, 0, 418, 445, 297, 0, 308, 412, 406, 0, 0, 502, 510, 201, 0, 205,
  0, 199, 195, 343, 0, 318, 405, 429, 0, 0, 311, 321, 212, 0, 200, 320, 301, 0]

theorem paths_eq : openPaths subDepth (top 194) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 194) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 18 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 20 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 36 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 37 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 41 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 68 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 95 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 103 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 115 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 120 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 123 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 124 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 128 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 132 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 133 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 145 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 147 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 149 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 152 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 155 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 164 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 167 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 172 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 174 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 179 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 182 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 184 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 188 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 189 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 191 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 192 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 193 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 196 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 197 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 198 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 200 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 201 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 205 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 206 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 207 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 209 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 210 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 211 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 214 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 215 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 218 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 223 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 225 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 228 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 229 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 232 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 236 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 241 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 243 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 246 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 247 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 250 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 254 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 256 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 259 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 263 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 267 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 270 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 271 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 275 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 279 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 282 := forall_lt_chunk a103 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 194) :=
  covered_of_runs (top_valid 194) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part194
