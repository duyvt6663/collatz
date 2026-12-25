import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 410 of 530 (184 runs). -/

namespace Collatz.Floor40.Part410

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  84, 52, 116, 12, 76, 44, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26,
  90, 58, 70, 22, 86, 118, 78, 46, 110, 30, 94, 62, 126, 1, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67,
  35, 99, 19, 83, 51, 115, 75, 43, 107, 27, 91, 59, 123, 7, 39, 103, 15, 79, 47, 111, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  203, 0, 203, 317, 298, 0, 0, 204, 204, 310, 0, 315, 212, 225, 0, 0, 199, 204, 305, 308, 0, 0,
  249, 232, 420, 0, 417, 292, 335, 0, 0, 299, 311, 459, 0, 402, 492, 523, 0, 0, 401, 420, 412, 0,
  436, 315, 301, 0, 0, 202, 209, 311, 0, 316, 323, 309, 0, 0, 407, 400, 310, 0, 316, 205, 232, 0,
  0, 315, 316, 244, 0, 214, 219, 210, 0, 214, 229, 0, 213, 214, 0, 0, 307, 310, 211, 212, 0, 198,
  0, 218, 317, 309, 0, 0, 200, 201, 303, 0, 310, 421, 455, 0, 0, 317, 319, 214, 0, 206, 226, 207,
  0, 195, 0, 209, 309, 299, 0, 0, 402, 446, 318, 0, 301, 200, 209, 0, 0, 305, 312, 410, 0, 406,
  310, 312, 0, 0, 421, 444, 524, 0, 500, 307, 300, 0, 0, 418, 402, 305, 0, 296, 213, 218, 0, 0,
  302, 310, 405, 0, 405, 513, 506, 0, 0, 414, 421, 508, 0, 513, 629, 621, 0, 0, 517, 530, 407, 0,
  415, 507, 494, 0, 0, 430, 400, 412, 0, 412, 299, 312, 0, 0, 216, 208, 292, 0, 315, 298, 331, 0,
  0, 424, 421, 310, 0, 316, 203, 222, 0, 0, 414, 401, 295, 0, 317, 300, 305, 0, 0, 418, 408, 503,
  0, 497, 421, 429, 0, 207, 0, 199, 312, 310, 0, 0, 206, 210, 291, 0, 329, 457, 414, 0, 0, 302,
  314, 216, 0, 211, 208, 224, 0, 215, 0, 242, 301, 305, 0, 209, 0, 199, 296, 320, 0, 0, 315, 314,
  390, 0, 405, 0, 201, 225, 298, 0, 308, 205, 197, 0]

theorem paths_eq : openPaths subDepth (top 410) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 410) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 4 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 9 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 12 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 17 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 19 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 24 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 26 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 32 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 35 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 36 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 37 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 40 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 41 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 54 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 58 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 62 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 67 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 69 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 73 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 78 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 87 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 91 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 96 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 99 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 113 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 119 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 122 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 127 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 129 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 131 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 133 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 137 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 138 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 140 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 141 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 145 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 146 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 149 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 156 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 158 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 159 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 160 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 163 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 164 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 165 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 167 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 168 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 169 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 172 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 173 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 174 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 176 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 177 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 178 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 181 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 182 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 183 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 185 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 187 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 192 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 195 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 199 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 200 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 203 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 208 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 209 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 212 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 214 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 218 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 219 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 221 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 222 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 223 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 227 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 229 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 234 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 237 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 238 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 242 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 246 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 251 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 253 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 258 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 262 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 264 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 268 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 272 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 276 := forall_lt_chunk a99 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 410) :=
  covered_of_runs (top_valid 410) paths_eq (by decide) (by decide)
    (fun i hi => a100 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part410
