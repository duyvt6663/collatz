import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 473 of 530 (188 runs). -/

namespace Collatz.Floor40.Part473

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  104, 24, 56, 120, 4, 68, 36, 20, 84, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106,
  26, 90, 58, 122, 6, 70, 38, 102, 86, 54, 118, 78, 30, 94, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  41, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  67, 35, 99, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 103, 23, 87, 55, 119, 15, 47,
  111]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 207, 195, 205, 0, 210, 0, 205, 210, 313, 0, 327, 300, 327, 0, 0, 410, 409, 304, 0, 302, 0,
  341, 313, 219, 0, 197, 0, 198, 212, 313, 0, 311, 204, 204, 0, 203, 0, 209, 315, 304, 0, 0, 211,
  216, 320, 0, 304, 412, 413, 0, 0, 318, 298, 215, 0, 212, 301, 308, 0, 0, 409, 415, 494, 0, 513,
  405, 434, 0, 0, 405, 401, 309, 0, 341, 201, 234, 0, 0, 294, 331, 218, 0, 206, 321, 306, 0, 0,
  311, 301, 414, 0, 424, 0, 221, 212, 304, 0, 334, 204, 229, 0, 210, 0, 206, 226, 0, 227, 318, 296,
  0, 207, 0, 212, 211, 201, 0, 0, 336, 305, 296, 0, 309, 394, 413, 0, 0, 434, 412, 304, 0, 307,
  412, 422, 0, 0, 526, 520, 218, 0, 212, 0, 218, 201, 308, 0, 306, 415, 394, 0, 0, 303, 302, 237,
  0, 223, 311, 303, 0, 0, 416, 434, 305, 0, 294, 216, 200, 0, 0, 309, 304, 501, 0, 501, 399, 415,
  0, 0, 427, 438, 311, 0, 293, 324, 314, 0, 0, 417, 431, 508, 0, 490, 440, 406, 0, 0, 482, 514,
  583, 0, 587, 503, 512, 0, 0, 423, 396, 225, 0, 211, 301, 298, 0, 0, 298, 288, 409, 0, 425, 0,
  227, 228, 295, 0, 294, 208, 206, 0, 0, 306, 289, 202, 0, 224, 400, 429, 0, 0, 305, 335, 315, 0,
  309, 408, 412, 0, 0, 537, 515, 400, 0, 421, 218, 217, 0, 0, 311, 296, 212, 221, 0, 0, 215, 207,
  305, 0, 305, 322, 314, 0, 0, 407, 427, 213, 0, 213, 0, 206, 207, 305, 0, 309]

theorem paths_eq : openPaths subDepth (top 473) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 473) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 16 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 23 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 36 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 45 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 48 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 63 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 65 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 66 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 67 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 70 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 71 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 95 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 98 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 109 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 124 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 128 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 131 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 133 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 136 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 140 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 144 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 147 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 148 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 152 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 156 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 160 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 161 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 164 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 169 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 171 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 173 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 174 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 175 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 178 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 179 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 182 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 184 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 188 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 189 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 191 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 192 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 193 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 196 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 197 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 198 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 200 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 201 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 202 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 205 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 206 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 209 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 211 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 215 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 218 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 221 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 224 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 229 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 233 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 235 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 239 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 244 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 247 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 248 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 249 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 251 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 253 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 262 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 266 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 272 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 279 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 282 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 473) :=
  covered_of_runs (top_valid 473) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part473
