import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 81 of 530 (188 runs). -/

namespace Collatz.Floor40.Part081

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 10, 74, 42, 106, 26, 90, 58, 122, 70,
  38, 102, 22, 86, 54, 118, 14, 78, 110, 1, 65, 33, 17, 81, 49, 113, 9, 73, 41, 105, 25, 89, 57,
  121, 5, 69, 37, 101, 21, 85, 53, 45, 93, 61, 125, 3, 35, 99, 51, 115, 27, 91, 59, 71, 23, 87, 119]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  306, 308, 0, 0, 402, 395, 314, 0, 314, 207, 208, 0, 0, 407, 419, 514, 0, 514, 317, 316, 0, 0,
  404, 431, 215, 0, 208, 307, 299, 0, 211, 0, 196, 203, 204, 0, 0, 319, 325, 315, 0, 300, 405, 405,
  0, 0, 199, 255, 317, 0, 319, 314, 327, 0, 0, 405, 413, 398, 0, 431, 297, 319, 0, 0, 403, 458,
  492, 0, 549, 505, 518, 0, 0, 395, 423, 411, 0, 416, 356, 320, 0, 0, 514, 494, 411, 0, 422, 594,
  612, 0, 0, 502, 494, 320, 0, 303, 411, 417, 0, 0, 322, 308, 219, 0, 203, 310, 294, 0, 0, 231,
  209, 202, 0, 225, 0, 436, 410, 303, 0, 309, 214, 204, 0, 0, 308, 300, 508, 0, 509, 417, 420, 0,
  0, 407, 406, 288, 0, 316, 0, 205, 208, 302, 0, 321, 202, 215, 0, 0, 325, 314, 446, 0, 454, 336,
  295, 0, 0, 200, 196, 206, 0, 203, 316, 316, 0, 209, 0, 194, 0, 310, 306, 230, 0, 208, 207, 209,
  0, 306, 0, 301, 208, 224, 0, 0, 433, 406, 297, 0, 291, 530, 515, 0, 0, 421, 419, 406, 0, 401,
  298, 313, 0, 0, 205, 217, 313, 0, 300, 306, 322, 0, 0, 403, 439, 319, 0, 333, 415, 427, 0, 0,
  313, 323, 211, 0, 195, 299, 308, 0, 0, 208, 197, 253, 0, 217, 209, 219, 0, 203, 204, 0, 0, 305,
  300, 204, 0, 218, 307, 321, 0, 431, 0, 406, 313, 302, 0, 206, 197, 0, 0, 297, 315, 295, 304, 0,
  0, 226, 241, 215, 0, 203, 214, 0, 230, 207, 0, 219, 313, 322, 0, 208, 0, 232]

theorem paths_eq : openPaths subDepth (top 81) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 81) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 13 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 17 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 18 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 22 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 26 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 28 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 33 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 38 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 41 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 43 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 47 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 50 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 52 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 57 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 59 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 61 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 65 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 66 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 68 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 69 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 70 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 73 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 74 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 75 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 77 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 79 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 82 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 83 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 84 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 86 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 87 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 88 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 91 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 93 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 96 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 97 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 101 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 105 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 109 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 113 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 116 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 119 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 124 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 126 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 128 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 129 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 130 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 133 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 134 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 137 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 141 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 144 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 149 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 152 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 154 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 159 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 163 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 169 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 171 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 175 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 179 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 184 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 185 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 188 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 189 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 190 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 193 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 194 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 195 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 197 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 199 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 204 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 207 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 211 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 212 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 215 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 217 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 221 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 225 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 229 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 233 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 237 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 246 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 249 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 251 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 253 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 259 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 261 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 265 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 269 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 273 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 277 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 81) :=
  covered_of_runs (top_valid 81) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part081
