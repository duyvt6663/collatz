import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 199 of 530 (188 runs). -/

namespace Collatz.Floor40.Part199

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 40, 104, 24, 88, 56, 120, 68, 36, 100, 20, 12, 76, 44, 108,
  28, 60, 124, 2, 66, 34, 10, 74, 106, 26, 90, 46, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 41, 105, 25, 57, 121, 85, 53, 117, 13, 77, 45, 29, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51,
  115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 79, 47, 111, 31, 95, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  189, 0, 218, 304, 298, 0, 0, 311, 312, 408, 0, 450, 424, 439, 0, 0, 296, 297, 441, 0, 433, 527,
  495, 0, 0, 204, 201, 200, 223, 0, 0, 297, 302, 409, 0, 399, 323, 327, 0, 0, 222, 204, 311, 0,
  305, 0, 209, 220, 309, 0, 318, 195, 215, 0, 0, 199, 195, 300, 0, 323, 225, 206, 0, 0, 395, 425,
  307, 0, 323, 213, 203, 0, 203, 0, 228, 308, 305, 0, 0, 303, 302, 209, 0, 239, 210, 205, 0, 419,
  449, 0, 0, 296, 306, 311, 317, 0, 0, 225, 204, 309, 0, 292, 221, 219, 0, 207, 210, 0, 0, 302,
  314, 220, 0, 220, 497, 490, 0, 0, 405, 458, 408, 0, 438, 310, 321, 0, 0, 207, 197, 293, 0, 327,
  309, 317, 0, 0, 420, 437, 293, 0, 313, 218, 210, 0, 0, 427, 428, 311, 0, 301, 210, 203, 0, 203,
  0, 205, 331, 309, 0, 205, 211, 0, 0, 319, 333, 206, 0, 236, 318, 308, 0, 0, 222, 202, 201, 0,
  207, 0, 320, 313, 205, 0, 229, 410, 413, 0, 0, 297, 303, 517, 0, 510, 409, 405, 0, 0, 602, 616,
  511, 0, 502, 429, 417, 0, 0, 347, 330, 417, 0, 408, 495, 554, 0, 0, 315, 341, 415, 0, 407, 311,
  318, 0, 0, 217, 208, 415, 0, 397, 510, 501, 0, 0, 300, 307, 408, 0, 427, 301, 318, 0, 0, 219,
  213, 442, 0, 412, 308, 312, 0, 0, 305, 300, 423, 0, 412, 513, 505, 0, 0, 443, 420, 206, 221, 0,
  0, 306, 305, 214, 0, 213, 321, 309, 0, 0, 410, 412, 323, 0, 349, 214, 197, 0]

theorem paths_eq : openPaths subDepth (top 199) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 199) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 11 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 17 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 20 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 21 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 22 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 26 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 31 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 33 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 35 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 37 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 46 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 50 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 64 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 65 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 68 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 72 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 76 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 84 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 87 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 102 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 106 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 114 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 120 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 122 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 124 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 129 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 132 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 136 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 140 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 145 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 146 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 153 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 163 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 165 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 169 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 174 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 179 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 183 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 184 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 188 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 189 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 191 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 192 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 193 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 196 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 197 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 198 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 200 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 201 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 202 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 206 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 209 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 210 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 211 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 214 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 216 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 218 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 220 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 225 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 227 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 228 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 229 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 232 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 234 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 236 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 238 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 243 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 245 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 247 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 251 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 254 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 255 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 256 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 259 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 260 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 262 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 270 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 274 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 199) :=
  covered_of_runs (top_valid 199) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part199
