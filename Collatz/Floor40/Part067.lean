import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 67 of 530 (188 runs). -/

namespace Collatz.Floor40.Part067

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 50, 114, 26, 90, 58, 6, 70, 38, 102, 22, 86, 54,
  118, 14, 78, 46, 110, 30, 94, 126, 1, 33, 97, 17, 81, 49, 113, 9, 73, 41, 121, 5, 69, 37, 101,
  21, 85, 53, 117, 13, 77, 109, 29, 93, 61, 125, 67, 35, 99, 19, 7, 39, 103, 79, 47, 111, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 435, 456, 518, 0, 494, 314, 315, 0, 0, 395, 403, 321, 0, 300, 197, 223, 0, 0, 410, 440, 314,
  0, 296, 605, 582, 0, 0, 484, 523, 458, 0, 417, 517, 520, 0, 0, 423, 405, 498, 0, 500, 316, 301,
  0, 0, 401, 419, 322, 0, 309, 418, 446, 0, 0, 308, 311, 206, 0, 232, 309, 298, 0, 0, 208, 212,
  213, 0, 194, 0, 398, 428, 320, 0, 286, 208, 206, 0, 0, 311, 321, 529, 0, 500, 418, 397, 0, 0,
  415, 404, 320, 0, 307, 314, 303, 0, 0, 221, 213, 467, 0, 407, 314, 301, 0, 0, 214, 204, 203, 210,
  0, 0, 294, 300, 311, 306, 0, 0, 202, 202, 211, 0, 230, 0, 403, 423, 304, 0, 345, 437, 426, 0, 0,
  496, 521, 303, 0, 303, 442, 408, 0, 0, 304, 318, 238, 0, 225, 407, 405, 0, 0, 315, 304, 233, 0,
  202, 318, 294, 0, 0, 198, 211, 298, 0, 291, 0, 231, 213, 210, 0, 212, 0, 215, 203, 327, 0, 309,
  403, 425, 0, 0, 298, 301, 198, 0, 239, 324, 306, 0, 0, 308, 298, 219, 0, 212, 214, 226, 0, 224,
  0, 209, 298, 314, 0, 0, 443, 422, 306, 0, 303, 213, 214, 0, 0, 420, 404, 516, 0, 522, 330, 320,
  0, 0, 399, 416, 200, 0, 198, 322, 321, 0, 229, 0, 198, 204, 204, 0, 0, 310, 301, 330, 0, 319,
  407, 428, 0, 206, 0, 221, 322, 306, 0, 0, 205, 206, 205, 0, 214, 198, 0, 227, 0, 209, 214, 333,
  0, 294, 299, 0, 314, 302, 315, 0, 0, 407, 437, 0, 308, 321, 213, 0, 209]

theorem paths_eq : openPaths subDepth (top 67) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 67) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 10 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 12 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 15 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 20 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 24 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 25 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 28 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 29 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 30 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 32 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 33 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 34 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 37 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 38 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 39 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 41 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 42 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 46 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 47 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 50 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 52 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 56 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 60 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 64 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 68 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 71 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 74 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 79 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 81 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 83 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 84 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 85 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 88 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 89 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 94 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 99 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 101 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 103 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 108 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 113 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 115 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 120 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 124 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 125 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 128 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 130 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 133 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 134 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 135 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 138 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 139 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 143 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 147 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 148 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 152 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 156 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 160 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 164 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 168 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 173 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 176 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 178 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 182 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 186 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 190 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 192 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 196 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 201 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 205 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 206 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 214 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 215 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 216 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 218 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 219 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 223 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 224 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 227 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 229 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 234 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 239 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 242 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 244 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 248 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 250 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 255 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 260 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 264 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 267 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 274 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 278 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 67) :=
  covered_of_runs (top_valid 67) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part067
