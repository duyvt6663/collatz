import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 245 of 530 (184 runs). -/

namespace Collatz.Floor40.Part245

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 32, 96, 16, 80, 48, 112, 8, 72, 40, 120, 4, 68, 36, 100, 20, 84, 52, 116, 12, 76, 108, 28, 92,
  60, 124, 6, 38, 102, 14, 78, 46, 110, 94, 62, 126, 1, 65, 33, 97, 17, 49, 113, 25, 89, 57, 5, 69,
  37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 125, 3, 67, 35, 99, 19, 83, 51, 11, 75, 43,
  107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  233, 0, 207, 0, 200, 205, 329, 0, 307, 409, 439, 0, 0, 320, 310, 221, 0, 214, 328, 305, 0, 0,
  317, 301, 207, 0, 213, 210, 199, 0, 212, 0, 197, 334, 308, 0, 0, 406, 433, 301, 0, 314, 200, 210,
  0, 0, 396, 448, 500, 0, 511, 300, 320, 0, 0, 415, 414, 199, 0, 219, 311, 298, 0, 234, 0, 210,
  209, 218, 0, 0, 301, 304, 304, 0, 310, 424, 431, 0, 223, 0, 218, 0, 200, 207, 326, 0, 309, 0,
  201, 215, 305, 0, 324, 330, 310, 0, 0, 414, 423, 206, 193, 0, 0, 343, 329, 202, 0, 212, 326, 321,
  0, 0, 212, 209, 406, 0, 427, 338, 301, 0, 0, 202, 198, 209, 211, 0, 0, 313, 310, 313, 310, 0, 0,
  201, 206, 213, 0, 212, 0, 427, 415, 320, 0, 314, 444, 412, 0, 0, 523, 492, 304, 0, 304, 410, 411,
  0, 0, 309, 302, 204, 0, 244, 432, 403, 0, 0, 312, 310, 201, 0, 211, 327, 315, 0, 0, 207, 208,
  323, 0, 310, 0, 226, 212, 297, 0, 297, 400, 420, 0, 0, 316, 320, 235, 0, 206, 306, 310, 0, 0,
  206, 205, 209, 0, 206, 0, 419, 419, 301, 0, 348, 196, 204, 0, 0, 296, 304, 517, 0, 523, 425, 398,
  0, 0, 415, 398, 313, 0, 298, 624, 601, 0, 0, 516, 507, 408, 0, 406, 504, 496, 0, 0, 425, 410,
  528, 0, 491, 305, 307, 0, 0, 419, 405, 304, 0, 291, 199, 214, 0, 0, 408, 419, 315, 0, 301, 302,
  301, 0, 0, 412, 412, 516, 0, 515, 405, 414, 0]

theorem paths_eq : openPaths subDepth (top 245) = paths := by decide +kernel

theorem paths_len : paths.length = 92 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 245) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 5 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 8 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 10 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 14 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 18 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 28 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 33 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 37 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 38 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 41 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 46 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 47 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 48 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 50 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 51 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 55 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 56 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 59 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 61 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 66 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 71 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 74 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 76 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 80 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 84 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 88 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 92 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 94 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 98 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 100 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 104 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 108 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 112 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 114 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 116 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 118 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 123 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 130 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 135 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 139 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 140 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 143 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 145 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 148 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 149 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 152 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 154 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 158 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 162 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 163 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 167 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 171 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 179 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 183 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 186 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 187 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 191 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 195 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 199 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 203 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 206 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 209 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 214 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 216 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 218 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 219 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 220 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 223 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 224 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 227 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 228 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 229 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 232 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 233 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 234 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 236 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 237 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 238 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 241 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 242 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 243 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 245 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 247 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 251 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 254 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 259 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 260 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 263 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 265 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 269 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 270 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 272 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 273 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 274 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 245) :=
  covered_of_runs (top_valid 245) paths_eq (by decide) (by decide)
    (fun i hi => a99 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part245
