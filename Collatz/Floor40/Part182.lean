import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 182 of 530 (188 runs). -/

namespace Collatz.Floor40.Part182

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  80, 48, 112, 8, 72, 40, 24, 88, 56, 120, 4, 68, 36, 100, 20, 52, 116, 12, 76, 44, 108, 28, 92,
  60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 74, 42, 106, 26, 90, 58, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 41, 89, 57, 121, 5, 69, 101, 21, 85, 29, 61, 125, 3,
  35, 99, 19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 55, 119, 15, 31,
  95, 63]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  203, 206, 0, 0, 307, 319, 212, 0, 215, 302, 330, 0, 0, 208, 224, 206, 0, 201, 0, 318, 320, 246,
  0, 225, 412, 416, 0, 0, 313, 311, 322, 0, 307, 216, 208, 0, 0, 423, 403, 319, 0, 323, 210, 195,
  0, 231, 0, 200, 313, 323, 0, 0, 201, 210, 302, 0, 307, 343, 303, 0, 0, 443, 400, 452, 0, 417,
  328, 302, 0, 0, 405, 440, 519, 0, 528, 307, 302, 0, 0, 207, 221, 453, 0, 430, 314, 317, 0, 0,
  310, 324, 407, 0, 403, 497, 496, 0, 0, 405, 418, 218, 205, 0, 0, 324, 316, 215, 0, 202, 309, 337,
  0, 0, 414, 433, 313, 0, 312, 207, 204, 0, 0, 308, 304, 412, 0, 411, 306, 309, 0, 0, 214, 239,
  417, 0, 404, 490, 539, 0, 0, 304, 295, 413, 0, 409, 419, 405, 0, 0, 315, 306, 421, 0, 396, 507,
  502, 0, 0, 627, 600, 519, 0, 526, 444, 428, 0, 0, 519, 521, 207, 235, 0, 225, 201, 0, 0, 313,
  305, 213, 0, 216, 419, 427, 0, 0, 319, 298, 306, 303, 0, 0, 228, 224, 310, 0, 302, 248, 211, 0,
  232, 0, 206, 332, 303, 0, 0, 212, 210, 214, 213, 0, 0, 312, 310, 427, 0, 421, 320, 324, 0, 0,
  231, 241, 316, 0, 297, 416, 390, 0, 0, 318, 311, 405, 0, 414, 525, 500, 0, 0, 335, 298, 394, 0,
  404, 309, 302, 0, 0, 202, 212, 304, 0, 305, 196, 201, 0, 0, 402, 437, 298, 0, 302, 225, 220, 0,
  206, 0, 211, 308, 315, 0, 0, 201, 203, 306, 0, 304, 233, 202, 0, 0, 203, 216]

theorem paths_eq : openPaths subDepth (top 182) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 182) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 13 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 20 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 29 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 54 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 57 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 61 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 62 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 63 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 65 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 71 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 72 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 75 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 83 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 85 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 89 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 93 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 94 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 97 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 98 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 100 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 104 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 108 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 112 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 113 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 116 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 121 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 123 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 125 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 127 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 132 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 134 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 135 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 136 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 139 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 141 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 143 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 144 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 145 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 149 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 152 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 153 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 154 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 157 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 158 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 159 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 161 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 162 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 163 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 166 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 167 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 169 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 177 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 180 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 181 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 185 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 187 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 192 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 195 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 200 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 202 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 207 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 215 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 217 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 222 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 225 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 226 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 230 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 233 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 234 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 235 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 238 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 240 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 243 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 247 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 256 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 260 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 264 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 268 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 273 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 281 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 182) :=
  covered_of_runs (top_valid 182) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part182
