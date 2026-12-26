import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 159 of 530 (188 runs). -/

namespace Collatz.Floor40.Part159

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 36, 100, 20, 84, 52, 116, 12, 76,
  44, 124, 2, 66, 82, 50, 114, 10, 42, 106, 70, 38, 102, 22, 1, 33, 97, 17, 81, 49, 113, 9, 73, 41,
  105, 25, 89, 57, 121, 5, 69, 37, 101, 21, 53, 117, 29, 93, 61, 3, 67, 35, 99, 19, 83, 51, 115,
  11, 75, 43, 107, 27, 91, 59, 123, 7, 71, 39, 103, 23, 87, 55, 15, 79, 47, 111, 31, 95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  410, 0, 411, 303, 300, 0, 0, 232, 200, 307, 0, 323, 210, 227, 0, 0, 295, 322, 209, 206, 0, 0,
  303, 299, 420, 0, 418, 310, 294, 0, 0, 207, 217, 412, 0, 411, 505, 506, 0, 0, 304, 307, 415, 0,
  425, 215, 209, 0, 212, 0, 201, 315, 311, 0, 0, 403, 427, 295, 0, 310, 214, 223, 0, 0, 320, 302,
  320, 0, 307, 217, 209, 0, 0, 206, 208, 210, 203, 0, 0, 212, 194, 303, 0, 326, 312, 299, 0, 0,
  317, 321, 406, 0, 417, 224, 223, 0, 220, 0, 197, 314, 298, 0, 227, 212, 0, 0, 307, 303, 211, 0,
  219, 250, 229, 0, 204, 217, 0, 218, 0, 202, 301, 305, 0, 0, 410, 398, 339, 0, 320, 200, 213, 0,
  0, 310, 321, 422, 0, 456, 316, 323, 0, 0, 407, 417, 502, 0, 502, 297, 339, 0, 0, 400, 428, 306,
  0, 303, 199, 223, 0, 0, 321, 311, 203, 0, 207, 421, 425, 0, 0, 288, 300, 210, 0, 207, 0, 204,
  218, 298, 0, 295, 0, 316, 331, 202, 0, 221, 226, 202, 0, 406, 0, 399, 518, 519, 0, 0, 293, 311,
  415, 0, 419, 325, 324, 0, 0, 224, 208, 417, 0, 405, 304, 299, 0, 0, 617, 609, 489, 0, 514, 413,
  429, 0, 0, 502, 522, 407, 0, 424, 509, 493, 0, 0, 311, 339, 400, 0, 405, 322, 316, 0, 0, 410,
  428, 307, 0, 291, 221, 206, 0, 0, 335, 307, 216, 0, 217, 205, 205, 0, 438, 0, 408, 322, 294, 0,
  0, 211, 207, 303, 0, 361, 513, 504, 0, 0, 436, 386, 426, 0, 420, 317, 299, 0]

theorem paths_eq : openPaths subDepth (top 159) = paths := by decide +kernel

theorem paths_len : paths.length = 94 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 159) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 4 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 9 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 12 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 17 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 22 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 24 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 26 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 28 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 33 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 35 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 36 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 37 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 40 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 42 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 44 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 46 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 51 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 55 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 56 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 59 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 64 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 66 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 69 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 74 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 79 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 83 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 85 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 89 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 92 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 94 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 99 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 102 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 107 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 111 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 115 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 120 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 124 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 125 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 128 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 133 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 135 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 137 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 139 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 143 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 144 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 146 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 148 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 152 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 155 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 160 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 162 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 165 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 166 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 170 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 175 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 179 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 182 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 186 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 189 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 191 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 192 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 193 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 196 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 198 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 200 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 202 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 207 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 209 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 211 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 214 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 215 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 216 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 218 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 219 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 220 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 223 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 224 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 225 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 227 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 228 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 229 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 232 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 234 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 236 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 238 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 242 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 245 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 250 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 252 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 256 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 260 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 262 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 267 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 270 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 271 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 274 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 275 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 276 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 278 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 280 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 282 := forall_lt_chunk a101 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 159) :=
  covered_of_runs (top_valid 159) paths_eq (by decide) (by decide)
    (fun i hi => a102 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part159
