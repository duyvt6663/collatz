import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 462 of 530 (184 runs). -/

namespace Collatz.Floor40.Part462

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 20, 84, 52, 116, 76, 44,
  108, 28, 2, 34, 98, 18, 82, 50, 114, 10, 74, 42, 1, 65, 33, 17, 81, 49, 113, 9, 73, 41, 105, 25,
  89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 93, 61, 125, 3, 67, 35, 99, 19, 83, 51, 115, 11, 75, 43,
  107, 27, 91, 59, 123, 7, 71, 39, 103, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 300, 326, 216, 0, 211, 393, 414, 0, 0, 297, 306, 224, 0, 204, 0, 200, 216, 318, 0, 330, 209,
  204, 0, 0, 321, 300, 322, 0, 316, 411, 413, 0, 0, 408, 407, 296, 0, 299, 411, 434, 0, 0, 512,
  530, 314, 0, 318, 228, 230, 0, 0, 232, 212, 323, 328, 0, 0, 202, 224, 412, 0, 419, 321, 312, 0,
  202, 0, 233, 302, 300, 0, 0, 218, 203, 212, 0, 223, 209, 224, 0, 200, 0, 206, 309, 308, 0, 0,
  423, 407, 302, 0, 306, 206, 201, 0, 0, 308, 303, 307, 0, 314, 221, 205, 0, 0, 216, 207, 314, 0,
  305, 197, 211, 0, 0, 194, 213, 313, 295, 0, 0, 202, 208, 409, 0, 412, 318, 297, 0, 0, 487, 518,
  417, 0, 412, 411, 412, 0, 0, 306, 314, 198, 0, 205, 339, 310, 0, 0, 314, 299, 413, 0, 405, 319,
  312, 0, 0, 405, 413, 315, 0, 293, 230, 203, 0, 0, 305, 296, 203, 0, 205, 203, 200, 0, 0, 212,
  215, 307, 0, 300, 205, 224, 0, 0, 409, 418, 310, 0, 301, 445, 416, 0, 0, 531, 505, 315, 0, 317,
  399, 406, 0, 0, 327, 328, 215, 0, 213, 501, 519, 0, 0, 409, 428, 598, 0, 596, 506, 517, 0, 0,
  423, 414, 312, 0, 319, 420, 414, 0, 0, 507, 520, 216, 0, 218, 302, 325, 0, 0, 334, 330, 440, 0,
  422, 0, 244, 220, 303, 0, 309, 222, 217, 0, 0, 311, 343, 207, 0, 199, 422, 404, 0, 0, 310, 311,
  315, 0, 300, 418, 401, 0, 0, 493, 519, 454, 0, 413]

theorem paths_eq : openPaths subDepth (top 462) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 462) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 3 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 6 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 7 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 11 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 16 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 20 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 30 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 31 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 34 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 35 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 38 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 43 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 45 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 48 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 53 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 55 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 60 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 62 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 64 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 69 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 77 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 81 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 97 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 110 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 118 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 123 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 127 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 132 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 134 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 135 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 136 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 140 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 144 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 148 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 150 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 152 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 154 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 158 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 161 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 166 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 168 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 172 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 177 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 180 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 184 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 185 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 188 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 190 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 193 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 194 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 195 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 198 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 199 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 203 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 207 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 208 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 211 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 212 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 213 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 215 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 216 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 217 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 220 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 221 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 224 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 226 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 229 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 230 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 233 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 235 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 239 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 242 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 245 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 248 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 253 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 255 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 258 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 259 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 263 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 266 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 268 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 271 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 272 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 273 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 275 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 462) :=
  covered_of_runs (top_valid 462) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part462
