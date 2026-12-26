import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 165 of 530 (184 runs). -/

namespace Collatz.Floor40.Part165

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 18, 82, 50, 114, 74, 42, 106, 6, 70, 38, 102, 22,
  86, 54, 118, 14, 46, 110, 30, 94, 62, 126, 1, 65, 33, 97, 17, 49, 113, 9, 25, 89, 57, 5, 69, 37,
  101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 125, 23, 55, 119, 15, 79, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 304, 309, 404, 0, 392, 303, 319, 0, 0, 203, 199, 431, 0, 453, 494, 569, 0, 0, 336, 323, 407,
  0, 429, 422, 415, 0, 0, 312, 310, 400, 0, 398, 484, 521, 0, 0, 640, 587, 512, 0, 542, 415, 403,
  0, 0, 511, 504, 206, 215, 0, 0, 312, 308, 216, 0, 212, 301, 302, 0, 0, 427, 421, 306, 0, 323,
  217, 205, 0, 0, 354, 302, 425, 0, 418, 528, 510, 0, 0, 425, 436, 408, 0, 420, 307, 334, 0, 0,
  246, 225, 313, 0, 339, 305, 353, 0, 0, 212, 217, 205, 0, 224, 0, 303, 303, 212, 0, 214, 419, 433,
  0, 0, 313, 311, 206, 236, 0, 0, 319, 307, 210, 0, 209, 0, 201, 206, 321, 0, 301, 298, 300, 0, 0,
  440, 404, 409, 0, 415, 297, 298, 0, 0, 428, 434, 503, 0, 519, 211, 211, 0, 204, 0, 210, 311, 301,
  0, 0, 412, 414, 308, 0, 300, 205, 233, 0, 0, 310, 289, 374, 0, 313, 217, 216, 0, 0, 416, 444,
  310, 0, 334, 230, 213, 0, 224, 0, 227, 308, 310, 0, 0, 210, 232, 344, 0, 292, 196, 209, 0, 0,
  219, 209, 403, 450, 0, 0, 344, 317, 430, 0, 401, 500, 510, 0, 0, 332, 303, 423, 0, 415, 313, 294,
  0, 0, 195, 207, 419, 0, 421, 314, 307, 0, 0, 208, 203, 335, 0, 304, 204, 218, 0, 0, 316, 327,
  203, 224, 0, 201, 212, 0, 205, 0, 208, 311, 312, 0, 0, 214, 211, 310, 0, 323, 0, 219, 206, 211,
  0, 212, 312, 304, 0, 0, 308, 304, 427, 0, 414]

theorem paths_eq : openPaths subDepth (top 165) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 165) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 14 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 15 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 16 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 19 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 21 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 23 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 24 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 25 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 29 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 32 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 33 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 34 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 37 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 38 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 39 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 41 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 42 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 43 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 46 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 47 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 49 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 53 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 57 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 61 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 62 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 65 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 70 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 72 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 74 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 75 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 76 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 79 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 80 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 81 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 83 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 85 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 89 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 92 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 94 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 99 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 104 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 108 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 109 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 113 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 118 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 120 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 125 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 128 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 130 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 134 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 135 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 137 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 139 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 143 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 144 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 146 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 148 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 153 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 157 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 158 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 161 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 166 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 168 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 171 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 175 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 176 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 179 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 183 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 187 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 192 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 195 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 200 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 202 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 206 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 209 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 210 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 211 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 214 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 216 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 218 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 220 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 225 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 227 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 229 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 234 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 237 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 246 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 258 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 266 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 268 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 275 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 276 := forall_lt_chunk a100 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 165) :=
  covered_of_runs (top_valid 165) paths_eq (by decide) (by decide)
    (fun i hi => a101 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part165
