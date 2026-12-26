import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 427 of 530 (188 runs). -/

namespace Collatz.Floor40.Part427

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 116, 12,
  76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 82, 50, 114, 26, 90, 122, 6, 70, 38, 102, 22, 86,
  54, 118, 14, 78, 46, 110, 30, 94, 62, 65, 33, 97, 17, 81, 49, 113, 9, 73, 105, 57, 5, 69, 37,
  101, 21, 85, 53, 117, 13, 77, 45, 29, 93, 61, 125, 3, 35, 99, 83, 71, 39, 103, 15, 47, 111, 63,
  127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 498, 483, 427, 0, 411, 417, 410, 0, 0, 307, 309, 201, 0, 211, 327, 304, 0, 0, 310, 313, 397,
  0, 408, 526, 504, 0, 0, 601, 627, 511, 0, 481, 401, 423, 0, 0, 497, 498, 414, 0, 413, 411, 409,
  0, 0, 302, 305, 415, 0, 413, 309, 310, 0, 0, 207, 210, 311, 0, 324, 210, 207, 0, 0, 307, 298,
  197, 198, 0, 0, 303, 301, 433, 0, 413, 304, 320, 0, 0, 205, 197, 419, 0, 407, 481, 518, 0, 0,
  304, 298, 422, 0, 400, 268, 230, 0, 0, 300, 317, 311, 0, 299, 406, 411, 0, 194, 0, 212, 294, 311,
  0, 0, 238, 212, 221, 195, 0, 0, 302, 329, 208, 210, 0, 0, 330, 302, 418, 0, 409, 512, 507, 0, 0,
  417, 402, 426, 0, 423, 301, 325, 0, 0, 203, 218, 292, 0, 326, 314, 296, 0, 0, 411, 403, 308, 0,
  298, 212, 208, 0, 0, 332, 302, 197, 0, 216, 203, 218, 0, 221, 212, 0, 0, 310, 317, 197, 0, 208,
  304, 322, 0, 0, 423, 416, 314, 0, 293, 216, 202, 0, 0, 207, 204, 307, 0, 294, 0, 213, 204, 0,
  223, 234, 409, 412, 0, 0, 315, 300, 210, 0, 203, 315, 315, 0, 0, 544, 506, 430, 0, 428, 406, 410,
  0, 0, 304, 313, 302, 0, 306, 212, 205, 0, 0, 210, 202, 326, 304, 0, 0, 199, 222, 410, 0, 452,
  347, 308, 0, 0, 198, 220, 223, 197, 0, 0, 304, 311, 214, 215, 0, 216, 217, 0, 0, 328, 317, 214,
  0, 197, 0, 321, 315, 427, 412, 0, 0, 314, 301, 0, 222, 215, 296, 0, 302]

theorem paths_eq : openPaths subDepth (top 427) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 427) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 5 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 6 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 7 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 11 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 15 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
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
theorem a24 : A 43 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 47 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 50 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 52 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 57 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 60 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 65 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 70 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 72 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 74 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 76 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 81 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 83 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 84 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 85 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 88 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 90 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 92 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 94 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 98 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 101 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 103 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 107 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 109 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 114 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 119 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 124 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 126 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 128 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 129 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 130 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 133 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 134 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 135 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 137 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 139 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 144 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 147 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 151 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 152 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 155 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 160 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 162 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 166 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 172 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 174 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 178 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 182 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 185 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 190 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 194 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 199 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 201 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 202 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 206 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 210 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 215 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 216 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 218 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 219 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 220 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 224 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 227 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 232 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 235 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 240 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 244 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 249 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 254 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 258 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 263 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 268 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 270 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 271 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 279 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 427) :=
  covered_of_runs (top_valid 427) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part427
