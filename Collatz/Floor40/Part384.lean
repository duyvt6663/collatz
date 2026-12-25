import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 384 of 530 (184 runs). -/

namespace Collatz.Floor40.Part384

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58, 122, 6,
  70, 38, 102, 22, 54, 118, 30, 94, 62, 1, 65, 33, 97, 17, 81, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 37, 101, 21, 85, 53, 117, 13, 77, 45, 125, 3, 67, 99, 19, 83, 51, 115, 11, 43, 107]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  305, 0, 307, 413, 404, 0, 0, 520, 482, 448, 0, 441, 410, 405, 0, 0, 296, 322, 205, 0, 201, 303,
  312, 0, 0, 314, 312, 405, 0, 401, 301, 318, 0, 0, 204, 215, 303, 0, 300, 218, 221, 0, 0, 206,
  209, 410, 441, 0, 0, 514, 517, 326, 0, 322, 448, 417, 0, 0, 301, 318, 203, 0, 209, 407, 405, 0,
  0, 309, 292, 623, 0, 599, 517, 512, 0, 0, 412, 410, 502, 0, 543, 402, 408, 0, 0, 512, 504, 299,
  0, 319, 419, 424, 0, 0, 221, 212, 203, 208, 0, 0, 339, 303, 412, 0, 416, 287, 321, 0, 0, 201,
  196, 298, 0, 342, 418, 422, 0, 0, 311, 294, 397, 0, 410, 526, 511, 0, 0, 330, 327, 402, 0, 425,
  300, 333, 0, 0, 213, 203, 304, 0, 322, 204, 236, 0, 0, 408, 407, 294, 0, 313, 215, 218, 0, 200,
  0, 230, 301, 315, 0, 332, 0, 311, 215, 204, 0, 0, 207, 228, 412, 394, 0, 0, 300, 304, 206, 0,
  201, 296, 300, 0, 0, 206, 221, 320, 0, 297, 0, 210, 214, 292, 0, 306, 404, 418, 0, 0, 299, 294,
  217, 0, 205, 408, 403, 0, 0, 517, 518, 312, 0, 308, 434, 413, 0, 0, 206, 202, 202, 209, 0, 0,
  308, 317, 409, 0, 403, 306, 292, 0, 0, 203, 215, 324, 0, 317, 310, 310, 0, 0, 203, 213, 206, 0,
  205, 0, 198, 203, 214, 0, 203, 301, 311, 0, 194, 0, 210, 225, 217, 0, 0, 301, 305, 310, 0, 307,
  405, 413, 0, 0, 204, 208, 209, 229, 0, 0, 313, 305]

theorem paths_eq : openPaths subDepth (top 384) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 384) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 8 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 9 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 12 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 13 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 17 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 21 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 25 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 27 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 31 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 36 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 39 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 44 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 46 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 49 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 50 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 51 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 54 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 55 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 59 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 63 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 64 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 68 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 69 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 71 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 72 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 73 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 76 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 77 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 78 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 80 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 81 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 82 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 85 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 86 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 87 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 90 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 91 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 95 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 100 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 102 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 104 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 106 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 111 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 114 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 115 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 119 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 122 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 123 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 124 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 127 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 129 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 131 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 133 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 138 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 141 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 145 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 146 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 149 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 153 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 157 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 161 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 166 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 168 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 169 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 173 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 177 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 181 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 185 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 189 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 192 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 193 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 197 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 201 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 202 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 205 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 206 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 207 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 210 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 211 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 215 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 220 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 222 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 224 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 226 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 231 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 234 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 238 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 242 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 246 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 250 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 255 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 260 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 263 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 265 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 269 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 274 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 276 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 384) :=
  covered_of_runs (top_valid 384) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part384
