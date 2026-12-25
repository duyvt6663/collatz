import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 484 of 530 (188 runs). -/

namespace Collatz.Floor40.Part484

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
  295, 300, 0, 0, 213, 214, 401, 0, 410, 305, 297, 0, 0, 301, 306, 410, 0, 416, 493, 504, 0, 0,
  401, 454, 205, 227, 0, 0, 297, 350, 195, 0, 200, 298, 297, 0, 0, 400, 406, 304, 0, 299, 216, 232,
  0, 0, 211, 206, 214, 207, 0, 0, 301, 311, 204, 216, 0, 231, 223, 0, 0, 302, 319, 310, 0, 295,
  406, 417, 0, 202, 0, 204, 310, 302, 0, 0, 193, 201, 217, 0, 255, 319, 301, 0, 201, 0, 216, 0,
  307, 310, 406, 0, 417, 298, 299, 0, 294, 0, 301, 217, 208, 0, 200, 0, 209, 206, 209, 0, 225, 0,
  206, 312, 301, 0, 0, 426, 417, 505, 0, 510, 303, 321, 0, 0, 433, 433, 300, 0, 319, 229, 209, 0,
  0, 403, 410, 315, 0, 304, 202, 211, 0, 0, 315, 333, 321, 0, 297, 395, 415, 0, 210, 0, 233, 298,
  305, 0, 0, 215, 212, 216, 203, 0, 199, 0, 201, 303, 306, 0, 0, 210, 196, 319, 0, 313, 0, 220,
  242, 214, 0, 215, 312, 325, 0, 0, 294, 300, 405, 0, 420, 422, 396, 0, 0, 532, 521, 521, 0, 484,
  633, 593, 0, 0, 302, 309, 409, 0, 412, 500, 496, 0, 0, 428, 422, 417, 0, 400, 304, 316, 0, 0,
  204, 215, 311, 0, 298, 514, 523, 0, 0, 416, 407, 407, 0, 401, 312, 322, 0, 0, 234, 215, 321, 0,
  308, 308, 298, 0, 0, 416, 451, 415, 0, 427, 314, 309, 0, 0, 421, 407, 499, 0, 505, 219, 202, 0,
  202, 0, 204, 297, 326, 0, 0, 423, 403, 295, 0, 296, 218, 199, 0, 0, 299, 301]

theorem paths_eq : openPaths subDepth (top 484) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 484) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 10 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 18 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 22 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 29 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 37 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 38 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 41 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 49 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 57 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 65 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 82 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 90 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 106 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 117 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 119 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 120 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 124 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 125 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 128 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 133 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 134 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 137 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 142 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 144 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 147 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 148 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 152 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 154 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 164 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 166 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 171 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 175 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 179 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 181 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 185 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 188 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 189 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 190 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 193 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 194 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 195 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 197 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 198 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 199 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 202 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 204 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 206 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 207 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 208 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 211 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 212 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 213 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 215 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 217 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 222 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 225 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 226 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 231 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 235 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 240 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 243 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 247 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 248 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 249 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 258 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 262 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 267 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 271 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 272 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 275 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 280 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 282 := forall_lt_chunk a103 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 484) :=
  covered_of_runs (top_valid 484) paths_eq (by decide) (by decide)
    (fun i hi => a104 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part484
