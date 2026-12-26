import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 317 of 530 (188 runs). -/

namespace Collatz.Floor40.Part317

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 40, 104, 88, 4, 68, 20, 52, 116, 76, 44, 108, 2, 66, 34, 98, 18, 82, 50, 10, 74, 42, 106, 26,
  90, 58, 122, 70, 38, 102, 22, 86, 54, 118, 14, 78, 110, 62, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 89, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 67,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 31, 95,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  201, 0, 211, 0, 210, 207, 299, 0, 322, 0, 210, 206, 0, 329, 309, 191, 0, 208, 299, 0, 310, 0,
  422, 453, 305, 0, 316, 0, 202, 212, 296, 0, 309, 209, 206, 0, 290, 0, 298, 432, 397, 0, 0, 331,
  304, 216, 0, 209, 318, 296, 0, 0, 204, 202, 209, 0, 210, 0, 430, 407, 309, 0, 307, 214, 211, 0,
  0, 327, 324, 503, 0, 508, 412, 409, 0, 0, 431, 403, 304, 0, 296, 0, 206, 215, 337, 0, 313, 206,
  215, 0, 0, 304, 324, 415, 0, 420, 312, 314, 0, 0, 200, 209, 204, 0, 215, 304, 317, 0, 200, 0,
  223, 213, 0, 205, 0, 398, 417, 321, 0, 303, 419, 443, 0, 0, 513, 521, 312, 0, 301, 412, 421, 0,
  0, 312, 309, 211, 0, 215, 407, 409, 0, 0, 309, 291, 217, 0, 215, 311, 326, 0, 0, 198, 219, 310,
  0, 292, 0, 221, 240, 496, 0, 503, 398, 408, 0, 0, 402, 425, 308, 0, 315, 209, 214, 0, 0, 299,
  307, 330, 0, 298, 402, 409, 0, 0, 519, 552, 604, 0, 604, 499, 512, 0, 0, 429, 396, 511, 0, 496,
  409, 418, 0, 0, 400, 410, 294, 0, 327, 0, 201, 226, 322, 0, 324, 209, 207, 0, 0, 303, 303, 402,
  0, 401, 311, 294, 0, 0, 229, 196, 310, 0, 303, 398, 417, 0, 0, 505, 518, 417, 0, 417, 417, 391,
  0, 0, 304, 337, 208, 0, 207, 312, 300, 0, 0, 228, 210, 310, 0, 308, 302, 303, 0, 0, 420, 440,
  203, 208, 0, 0, 317, 308, 217, 0, 221, 0, 231, 221, 315, 0, 315, 0, 207, 207]

theorem paths_eq : openPaths subDepth (top 317) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 317) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 23 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 30 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 38 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 44 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 56 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 59 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 62 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 67 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 69 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 71 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 72 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 73 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 76 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 77 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 92 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 95 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 102 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 106 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 111 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 115 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 116 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 121 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 126 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 129 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 130 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 134 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 138 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 139 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 143 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 147 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 151 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 155 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 159 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 161 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 162 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 163 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 166 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 167 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 170 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 175 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 177 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 180 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 181 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 184 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 185 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 186 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 188 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 189 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 190 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 193 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 194 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 195 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 197 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 198 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 199 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 202 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 203 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 206 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 210 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 213 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 218 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 221 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 223 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 228 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 231 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 232 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 235 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 236 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 237 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 239 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 240 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 241 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 245 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 249 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 253 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 257 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 259 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 263 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 265 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 269 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 274 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 278 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 282 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 317) :=
  covered_of_runs (top_valid 317) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part317
