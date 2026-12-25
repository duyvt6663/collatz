import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 343 of 530 (184 runs). -/

namespace Collatz.Floor40.Part343

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 68, 36, 100, 20, 84, 52, 92, 60, 124, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90,
  58, 122, 6, 70, 38, 102, 86, 54, 118, 78, 30, 94, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67,
  35, 99, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 103, 23, 87, 55, 119, 15, 47, 111]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  306, 0, 308, 395, 412, 0, 0, 305, 311, 203, 0, 212, 322, 293, 0, 0, 222, 229, 215, 0, 199, 233,
  188, 0, 0, 330, 322, 229, 0, 221, 0, 212, 207, 331, 0, 312, 195, 212, 0, 0, 322, 320, 422, 0,
  403, 301, 305, 0, 0, 196, 214, 310, 0, 326, 419, 417, 0, 0, 530, 501, 430, 0, 451, 420, 418, 0,
  0, 327, 339, 206, 0, 215, 324, 302, 0, 0, 228, 201, 336, 0, 332, 317, 296, 0, 0, 433, 407, 221,
  214, 0, 0, 322, 309, 202, 0, 202, 0, 212, 200, 0, 195, 206, 303, 0, 306, 0, 201, 202, 213, 0,
  223, 294, 326, 0, 0, 311, 349, 411, 0, 403, 422, 398, 0, 0, 311, 328, 415, 0, 420, 501, 497, 0,
  0, 194, 226, 218, 206, 0, 0, 309, 300, 403, 0, 418, 305, 294, 0, 0, 200, 214, 292, 0, 308, 411,
  420, 0, 0, 308, 306, 209, 0, 204, 316, 297, 0, 0, 513, 492, 399, 0, 438, 402, 431, 0, 0, 300,
  317, 315, 0, 299, 397, 421, 0, 0, 544, 525, 463, 0, 399, 515, 502, 0, 0, 630, 603, 490, 0, 530,
  409, 418, 0, 0, 207, 209, 313, 0, 307, 303, 311, 0, 0, 417, 410, 221, 222, 0, 0, 309, 299, 217,
  0, 203, 305, 309, 0, 0, 216, 214, 398, 0, 417, 310, 299, 0, 0, 303, 302, 399, 0, 420, 530, 497,
  0, 0, 398, 401, 197, 0, 219, 294, 295, 0, 213, 0, 212, 222, 213, 0, 0, 319, 297, 302, 0, 294,
  444, 416, 0, 0, 206, 208, 208, 213, 0, 0, 309, 325]

theorem paths_eq : openPaths subDepth (top 343) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 343) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 8 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 40 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 44 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 46 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 51 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 54 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 55 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 58 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 59 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 60 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 62 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 63 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 64 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 68 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 72 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 76 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 80 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 82 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 86 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 88 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 92 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 97 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 101 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 104 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 108 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 112 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 120 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 121 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 125 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 128 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 129 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 130 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 134 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 139 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 141 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 143 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 145 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 150 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 153 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 154 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 158 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 162 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 166 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 167 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 168 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 170 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 171 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 172 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 176 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 179 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 181 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 184 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 185 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 186 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 188 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 189 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 190 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 193 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 194 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 195 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 197 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 198 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 208 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 218 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 222 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 226 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 228 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 230 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 232 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 236 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 239 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 240 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 241 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 244 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 246 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 255 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 263 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 265 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 269 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 343) :=
  covered_of_runs (top_valid 343) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part343
