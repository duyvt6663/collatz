import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 490 of 530 (188 runs). -/

namespace Collatz.Floor40.Part490

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  72, 24, 88, 120, 4, 36, 100, 52, 116, 28, 92, 60, 2, 66, 34, 18, 82, 50, 114, 10, 74, 42, 106,
  26, 90, 58, 122, 6, 70, 38, 102, 22, 86, 54, 46, 94, 62, 126, 1, 65, 33, 97, 17, 81, 49, 113, 9,
  73, 105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3,
  67, 35, 99, 19, 83, 51, 11, 75, 43, 107, 27, 91, 59, 123, 71, 39, 103, 23, 87, 55, 119, 15, 79,
  111]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  205, 0, 208, 210, 0, 223, 292, 309, 0, 200, 0, 226, 323, 353, 0, 403, 0, 414, 310, 300, 0, 198,
  198, 0, 0, 295, 329, 334, 306, 0, 0, 199, 202, 202, 0, 212, 0, 298, 312, 210, 0, 201, 209, 207,
  0, 335, 0, 315, 209, 210, 0, 0, 413, 410, 323, 0, 306, 493, 502, 0, 0, 391, 405, 408, 0, 417,
  316, 297, 0, 0, 214, 210, 341, 0, 311, 302, 315, 0, 0, 413, 412, 322, 0, 298, 425, 407, 0, 0,
  309, 307, 201, 0, 205, 317, 309, 0, 0, 199, 214, 208, 0, 207, 218, 220, 0, 220, 198, 0, 0, 320,
  310, 219, 0, 209, 311, 322, 0, 0, 390, 421, 305, 0, 308, 207, 202, 0, 0, 396, 404, 502, 0, 517,
  333, 301, 0, 0, 421, 418, 205, 0, 203, 300, 311, 0, 213, 0, 214, 203, 197, 0, 0, 306, 300, 367,
  0, 317, 400, 405, 0, 0, 201, 199, 306, 0, 307, 302, 308, 0, 0, 396, 421, 419, 0, 421, 309, 307,
  0, 0, 414, 418, 515, 0, 520, 498, 558, 0, 0, 410, 410, 437, 0, 421, 313, 303, 0, 0, 483, 499,
  413, 0, 404, 612, 603, 0, 0, 532, 512, 327, 0, 304, 436, 435, 0, 0, 317, 327, 223, 0, 196, 306,
  313, 0, 0, 204, 207, 222, 0, 250, 0, 422, 422, 320, 0, 296, 205, 212, 0, 0, 293, 308, 503, 0,
  518, 392, 422, 0, 0, 407, 400, 298, 0, 317, 0, 211, 209, 299, 0, 302, 198, 211, 0, 0, 309, 306,
  411, 0, 423, 301, 305, 0, 0, 215, 212, 210, 0, 214, 313, 290, 0, 208, 0, 204]

theorem paths_eq : openPaths subDepth (top 490) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 490) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 7 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 15 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 19 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 25 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 27 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 31 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 42 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 47 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 52 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 53 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 56 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 58 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 61 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 63 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 65 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 67 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 72 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 75 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 79 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 80 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 83 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 85 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 89 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 93 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 97 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 101 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 105 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 110 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 114 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 118 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 119 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 122 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 127 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 129 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 131 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 132 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 136 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 137 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 140 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 142 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 147 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 152 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 155 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 157 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 161 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 164 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 166 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 170 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 171 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 173 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 179 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 180 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 182 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 183 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 184 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 187 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 188 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 189 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 191 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 193 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 197 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 198 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 200 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 201 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 202 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 205 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 206 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 207 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 210 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 211 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 215 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 219 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 223 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 227 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 230 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 233 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 238 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 240 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 242 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 243 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 244 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 247 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 248 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 251 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 255 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 259 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 263 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 266 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 268 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 273 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 277 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 282 := forall_lt_chunk a97 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 490) :=
  covered_of_runs (top_valid 490) paths_eq (by decide) (by decide)
    (fun i hi => a98 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part490
