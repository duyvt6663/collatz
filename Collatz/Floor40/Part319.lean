import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 319 of 530 (184 runs). -/

namespace Collatz.Floor40.Part319

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 68, 36, 20, 84, 52, 116, 76, 44, 108, 2, 66, 34, 98, 18, 82, 50, 10, 74, 42, 106, 26, 90, 58,
  122, 70, 38, 102, 22, 86, 54, 118, 14, 78, 110, 62, 1, 65, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 67, 35, 99,
  19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 31, 95, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  325, 0, 325, 201, 211, 0, 0, 211, 214, 329, 300, 0, 0, 206, 224, 407, 0, 398, 306, 323, 0, 225,
  0, 205, 303, 328, 0, 0, 220, 218, 304, 305, 0, 0, 406, 406, 311, 0, 317, 202, 205, 0, 0, 300,
  320, 206, 0, 216, 218, 201, 0, 402, 0, 411, 316, 342, 0, 0, 206, 205, 302, 0, 308, 523, 492, 0,
  0, 420, 407, 441, 0, 409, 307, 310, 0, 207, 0, 215, 325, 309, 0, 0, 214, 221, 323, 0, 305, 408,
  417, 0, 0, 295, 317, 204, 0, 213, 211, 198, 0, 0, 316, 344, 206, 217, 0, 207, 204, 0, 410, 0,
  423, 316, 299, 0, 0, 413, 394, 524, 0, 525, 308, 304, 0, 0, 416, 408, 321, 0, 322, 203, 210, 0,
  0, 400, 408, 303, 0, 314, 216, 224, 0, 0, 329, 312, 214, 0, 229, 329, 329, 0, 211, 0, 203, 506,
  523, 0, 0, 414, 428, 440, 0, 416, 330, 310, 0, 0, 209, 203, 306, 0, 311, 307, 311, 0, 0, 402,
  429, 497, 0, 510, 591, 596, 0, 0, 502, 525, 409, 0, 398, 499, 497, 0, 0, 415, 423, 415, 0, 407,
  343, 304, 0, 238, 0, 206, 310, 313, 0, 0, 211, 208, 295, 0, 331, 409, 410, 0, 0, 309, 300, 200,
  0, 215, 293, 304, 0, 0, 413, 433, 508, 0, 506, 401, 417, 0, 0, 404, 403, 310, 0, 349, 208, 207,
  0, 0, 303, 292, 210, 0, 212, 330, 309, 0, 0, 302, 304, 417, 0, 440, 0, 217, 209, 327, 0, 312,
  223, 212, 0, 209, 0, 206, 297, 315, 0, 210, 0, 204]

theorem paths_eq : openPaths subDepth (top 319) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 319) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 43 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 45 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 49 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 55 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 60 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 63 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 64 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 67 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 68 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 69 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 73 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 78 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 82 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 86 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 101 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 108 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 110 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 116 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 117 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 119 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 120 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 124 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 125 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 128 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 133 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 134 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 137 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 142 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 144 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 148 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 153 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 157 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 158 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 161 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 163 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 168 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 171 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 175 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 176 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 177 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 179 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 180 := forall_lt_chunk a61 (by decide +kernel)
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
theorem a74 : A 199 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 204 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 208 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 212 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 214 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 218 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 222 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 226 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 227 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 228 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 230 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 231 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 232 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 235 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 236 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 239 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 244 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 246 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 250 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 254 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 257 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 263 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 271 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 319) :=
  covered_of_runs (top_valid 319) paths_eq (by decide) (by decide)
    (fun i hi => a99 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part319
