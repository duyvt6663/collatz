import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 401 of 530 (184 runs). -/

namespace Collatz.Floor40.Part401

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6,
  38, 102, 22, 86, 54, 118, 14, 78, 46, 1, 65, 97, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 117, 109, 29, 61, 125, 3, 67, 35, 99, 83, 51, 115, 27, 91, 123]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  412, 0, 409, 317, 322, 0, 0, 213, 205, 311, 0, 349, 497, 520, 0, 0, 419, 416, 416, 0, 407, 319,
  331, 0, 0, 309, 357, 212, 0, 199, 210, 211, 0, 305, 0, 315, 216, 213, 0, 0, 414, 420, 315, 0,
  315, 305, 305, 0, 0, 209, 200, 431, 0, 405, 295, 309, 0, 0, 322, 297, 418, 0, 435, 495, 493, 0,
  0, 440, 403, 460, 0, 447, 498, 486, 0, 0, 294, 321, 400, 0, 429, 418, 435, 0, 0, 514, 520, 499,
  0, 509, 621, 603, 0, 0, 427, 418, 305, 0, 312, 214, 207, 0, 0, 295, 298, 205, 0, 196, 308, 308,
  0, 204, 0, 207, 311, 313, 0, 0, 411, 415, 302, 0, 306, 208, 207, 0, 0, 459, 407, 500, 0, 524,
  312, 339, 0, 0, 405, 424, 215, 0, 209, 0, 207, 204, 332, 0, 334, 421, 413, 0, 0, 326, 309, 199,
  0, 202, 312, 302, 0, 0, 297, 309, 205, 0, 210, 222, 205, 0, 217, 210, 0, 0, 301, 313, 220, 216,
  0, 0, 200, 208, 294, 0, 301, 307, 303, 0, 0, 422, 398, 414, 0, 400, 510, 500, 0, 0, 305, 293,
  409, 0, 402, 300, 331, 0, 0, 193, 200, 400, 0, 427, 306, 296, 0, 0, 436, 408, 291, 0, 315, 196,
  207, 0, 0, 328, 311, 221, 0, 219, 313, 312, 0, 206, 0, 199, 223, 205, 0, 0, 201, 209, 202, 214,
  0, 0, 338, 313, 212, 0, 207, 311, 294, 0, 0, 300, 323, 408, 0, 445, 0, 208, 216, 314, 0, 329,
  221, 207, 0, 226, 0, 227, 322, 320, 0, 204, 0, 218]

theorem paths_eq : openPaths subDepth (top 401) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 401) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 13 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 16 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 22 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 30 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 35 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 55 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 62 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 63 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 64 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 67 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 68 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 69 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 71 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 72 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 73 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 77 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 80 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 81 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 82 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 85 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 86 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 87 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 89 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 90 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 91 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 94 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 95 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 98 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 103 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 107 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 109 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 114 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 118 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 119 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 122 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 127 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 128 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 129 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 131 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 132 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 136 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 137 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 140 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 144 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 147 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 148 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 152 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 156 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 160 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 162 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 172 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 174 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 182 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 184 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 189 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 191 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 192 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 193 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 196 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 198 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 200 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 202 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 207 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 209 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 211 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 215 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 218 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 223 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 225 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 229 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 234 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 239 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 244 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 246 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 254 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 257 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 260 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 263 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 267 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 271 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 401) :=
  covered_of_runs (top_valid 401) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part401
