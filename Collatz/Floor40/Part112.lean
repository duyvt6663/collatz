import Collatz.Floor40.Defs

/-! Packed sieve below `2 ^ 40`: generated kernel checks, node 112 of 530 (238 runs). -/

namespace Collatz.Floor40.Part112

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor40

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 64, 32, 96, 16, 80, 48, 112, 8, 72, 40, 104, 24, 88, 56, 120, 4, 68, 36, 100, 20, 84, 52, 116,
  12, 76, 44, 108, 28, 92, 60, 124, 2, 66, 34, 98, 18, 82, 50, 114, 10, 74, 42, 106, 26, 90, 58,
  122, 6, 70, 38, 102, 86, 54, 118, 14, 78, 46, 110, 30, 94, 62, 126, 1, 33, 97, 81, 9, 73, 41,
  105, 89, 57, 121, 69, 37, 101, 21, 85, 53, 117, 13, 77, 45, 109, 29, 93, 61, 125, 3, 67, 35, 99,
  19, 83, 51, 115, 11, 75, 43, 107, 27, 91, 7, 71, 39, 103, 23, 87, 55, 119, 15, 79, 47, 111, 31,
  95, 63, 127]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  620, 0, 611, 498, 528, 0, 0, 590, 604, 719, 0, 718, 499, 505, 0, 0, 617, 599, 522, 0, 494, 401,
  400, 0, 0, 521, 501, 629, 0, 625, 507, 530, 0, 0, 421, 406, 513, 0, 507, 417, 408, 0, 0, 398,
  419, 347, 0, 305, 215, 207, 0, 0, 308, 304, 310, 0, 317, 418, 442, 0, 0, 420, 417, 328, 0, 307,
  405, 408, 0, 0, 497, 516, 550, 0, 501, 461, 407, 0, 0, 412, 425, 295, 0, 295, 523, 534, 0, 0,
  411, 421, 629, 0, 598, 493, 495, 0, 0, 445, 400, 307, 0, 307, 400, 417, 0, 0, 522, 527, 306, 0,
  306, 419, 415, 0, 0, 301, 304, 236, 0, 211, 502, 506, 0, 0, 417, 407, 609, 0, 601, 516, 497, 0,
  0, 414, 413, 319, 0, 317, 406, 407, 0, 0, 505, 502, 206, 0, 204, 309, 308, 0, 0, 323, 323, 444,
  0, 424, 0, 203, 220, 314, 0, 322, 225, 219, 0, 0, 310, 354, 206, 0, 209, 413, 465, 0, 0, 300,
  306, 311, 0, 322, 405, 417, 0, 0, 501, 487, 398, 0, 420, 209, 195, 0, 204, 0, 209, 309, 322, 0,
  199, 0, 218, 216, 0, 210, 310, 295, 0, 0, 331, 303, 419, 0, 417, 0, 214, 205, 294, 0, 306, 222,
  199, 0, 204, 0, 219, 318, 296, 0, 0, 196, 213, 319, 0, 305, 424, 410, 0, 0, 300, 320, 201, 0,
  212, 315, 333, 0, 0, 428, 412, 512, 0, 492, 406, 412, 0, 0, 411, 417, 322, 0, 321, 201, 204, 0,
  0, 320, 310, 431, 0, 408, 304, 351, 0, 0, 407, 402, 522, 0, 493, 304, 309, 0, 0, 424, 398, 323,
  0, 333, 215, 203, 0, 0, 415, 411, 324, 0, 304, 203, 206, 0, 0, 304, 312, 200, 0, 223, 312, 310,
  0, 494, 500, 0, 0, 421, 411, 415, 0, 418, 304, 311, 0, 0, 197, 206, 328, 0, 313, 311, 318, 0, 0,
  411, 411, 505, 0, 501, 586, 602, 0, 0, 513, 506, 408, 0, 423, 524, 498, 0, 0, 405, 428, 395, 0,
  434, 312, 318, 0]

theorem paths_eq : openPaths subDepth (top 112) = paths := by decide +kernel

theorem paths_len : paths.length = 119 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 43 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOK bound laneBits memberExp laneExp groupSteps 43 1 subDepth (top 112) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
theorem a1 : A 2 := forall_lt_chunk a0 (by decide +kernel)
theorem a2 : A 3 := forall_lt_chunk a1 (by decide +kernel)
theorem a3 : A 4 := forall_lt_chunk a2 (by decide +kernel)
theorem a4 : A 7 := forall_lt_chunk a3 (by decide +kernel)
theorem a5 : A 8 := forall_lt_chunk a4 (by decide +kernel)
theorem a6 : A 9 := forall_lt_chunk a5 (by decide +kernel)
theorem a7 : A 11 := forall_lt_chunk a6 (by decide +kernel)
theorem a8 : A 12 := forall_lt_chunk a7 (by decide +kernel)
theorem a9 : A 13 := forall_lt_chunk a8 (by decide +kernel)
theorem a10 : A 16 := forall_lt_chunk a9 (by decide +kernel)
theorem a11 : A 17 := forall_lt_chunk a10 (by decide +kernel)
theorem a12 : A 18 := forall_lt_chunk a11 (by decide +kernel)
theorem a13 : A 20 := forall_lt_chunk a12 (by decide +kernel)
theorem a14 : A 21 := forall_lt_chunk a13 (by decide +kernel)
theorem a15 : A 22 := forall_lt_chunk a14 (by decide +kernel)
theorem a16 : A 25 := forall_lt_chunk a15 (by decide +kernel)
theorem a17 : A 26 := forall_lt_chunk a16 (by decide +kernel)
theorem a18 : A 27 := forall_lt_chunk a17 (by decide +kernel)
theorem a19 : A 29 := forall_lt_chunk a18 (by decide +kernel)
theorem a20 : A 30 := forall_lt_chunk a19 (by decide +kernel)
theorem a21 : A 31 := forall_lt_chunk a20 (by decide +kernel)
theorem a22 : A 34 := forall_lt_chunk a21 (by decide +kernel)
theorem a23 : A 35 := forall_lt_chunk a22 (by decide +kernel)
theorem a24 : A 36 := forall_lt_chunk a23 (by decide +kernel)
theorem a25 : A 38 := forall_lt_chunk a24 (by decide +kernel)
theorem a26 : A 39 := forall_lt_chunk a25 (by decide +kernel)
theorem a27 : A 40 := forall_lt_chunk a26 (by decide +kernel)
theorem a28 : A 43 := forall_lt_chunk a27 (by decide +kernel)
theorem a29 : A 44 := forall_lt_chunk a28 (by decide +kernel)
theorem a30 : A 47 := forall_lt_chunk a29 (by decide +kernel)
theorem a31 : A 52 := forall_lt_chunk a30 (by decide +kernel)
theorem a32 : A 54 := forall_lt_chunk a31 (by decide +kernel)
theorem a33 : A 57 := forall_lt_chunk a32 (by decide +kernel)
theorem a34 : A 58 := forall_lt_chunk a33 (by decide +kernel)
theorem a35 : A 61 := forall_lt_chunk a34 (by decide +kernel)
theorem a36 : A 62 := forall_lt_chunk a35 (by decide +kernel)
theorem a37 : A 65 := forall_lt_chunk a36 (by decide +kernel)
theorem a38 : A 67 := forall_lt_chunk a37 (by decide +kernel)
theorem a39 : A 70 := forall_lt_chunk a38 (by decide +kernel)
theorem a40 : A 71 := forall_lt_chunk a39 (by decide +kernel)
theorem a41 : A 72 := forall_lt_chunk a40 (by decide +kernel)
theorem a42 : A 74 := forall_lt_chunk a41 (by decide +kernel)
theorem a43 : A 75 := forall_lt_chunk a42 (by decide +kernel)
theorem a44 : A 76 := forall_lt_chunk a43 (by decide +kernel)
theorem a45 : A 79 := forall_lt_chunk a44 (by decide +kernel)
theorem a46 : A 80 := forall_lt_chunk a45 (by decide +kernel)
theorem a47 : A 83 := forall_lt_chunk a46 (by decide +kernel)
theorem a48 : A 84 := forall_lt_chunk a47 (by decide +kernel)
theorem a49 : A 85 := forall_lt_chunk a48 (by decide +kernel)
theorem a50 : A 88 := forall_lt_chunk a49 (by decide +kernel)
theorem a51 : A 89 := forall_lt_chunk a50 (by decide +kernel)
theorem a52 : A 90 := forall_lt_chunk a51 (by decide +kernel)
theorem a53 : A 92 := forall_lt_chunk a52 (by decide +kernel)
theorem a54 : A 93 := forall_lt_chunk a53 (by decide +kernel)
theorem a55 : A 94 := forall_lt_chunk a54 (by decide +kernel)
theorem a56 : A 97 := forall_lt_chunk a55 (by decide +kernel)
theorem a57 : A 98 := forall_lt_chunk a56 (by decide +kernel)
theorem a58 : A 101 := forall_lt_chunk a57 (by decide +kernel)
theorem a59 : A 103 := forall_lt_chunk a58 (by decide +kernel)
theorem a60 : A 106 := forall_lt_chunk a59 (by decide +kernel)
theorem a61 : A 107 := forall_lt_chunk a60 (by decide +kernel)
theorem a62 : A 108 := forall_lt_chunk a61 (by decide +kernel)
theorem a63 : A 111 := forall_lt_chunk a62 (by decide +kernel)
theorem a64 : A 112 := forall_lt_chunk a63 (by decide +kernel)
theorem a65 : A 116 := forall_lt_chunk a64 (by decide +kernel)
theorem a66 : A 120 := forall_lt_chunk a65 (by decide +kernel)
theorem a67 : A 121 := forall_lt_chunk a66 (by decide +kernel)
theorem a68 : A 124 := forall_lt_chunk a67 (by decide +kernel)
theorem a69 : A 125 := forall_lt_chunk a68 (by decide +kernel)
theorem a70 : A 126 := forall_lt_chunk a69 (by decide +kernel)
theorem a71 : A 128 := forall_lt_chunk a70 (by decide +kernel)
theorem a72 : A 129 := forall_lt_chunk a71 (by decide +kernel)
theorem a73 : A 130 := forall_lt_chunk a72 (by decide +kernel)
theorem a74 : A 133 := forall_lt_chunk a73 (by decide +kernel)
theorem a75 : A 134 := forall_lt_chunk a74 (by decide +kernel)
theorem a76 : A 137 := forall_lt_chunk a75 (by decide +kernel)
theorem a77 : A 139 := forall_lt_chunk a76 (by decide +kernel)
theorem a78 : A 142 := forall_lt_chunk a77 (by decide +kernel)
theorem a79 : A 143 := forall_lt_chunk a78 (by decide +kernel)
theorem a80 : A 146 := forall_lt_chunk a79 (by decide +kernel)
theorem a81 : A 148 := forall_lt_chunk a80 (by decide +kernel)
theorem a82 : A 152 := forall_lt_chunk a81 (by decide +kernel)
theorem a83 : A 155 := forall_lt_chunk a82 (by decide +kernel)
theorem a84 : A 158 := forall_lt_chunk a83 (by decide +kernel)
theorem a85 : A 161 := forall_lt_chunk a84 (by decide +kernel)
theorem a86 : A 166 := forall_lt_chunk a85 (by decide +kernel)
theorem a87 : A 168 := forall_lt_chunk a86 (by decide +kernel)
theorem a88 : A 171 := forall_lt_chunk a87 (by decide +kernel)
theorem a89 : A 172 := forall_lt_chunk a88 (by decide +kernel)
theorem a90 : A 176 := forall_lt_chunk a89 (by decide +kernel)
theorem a91 : A 179 := forall_lt_chunk a90 (by decide +kernel)
theorem a92 : A 181 := forall_lt_chunk a91 (by decide +kernel)
theorem a93 : A 184 := forall_lt_chunk a92 (by decide +kernel)
theorem a94 : A 185 := forall_lt_chunk a93 (by decide +kernel)
theorem a95 : A 186 := forall_lt_chunk a94 (by decide +kernel)
theorem a96 : A 188 := forall_lt_chunk a95 (by decide +kernel)
theorem a97 : A 190 := forall_lt_chunk a96 (by decide +kernel)
theorem a98 : A 195 := forall_lt_chunk a97 (by decide +kernel)
theorem a99 : A 198 := forall_lt_chunk a98 (by decide +kernel)
theorem a100 : A 203 := forall_lt_chunk a99 (by decide +kernel)
theorem a101 : A 205 := forall_lt_chunk a100 (by decide +kernel)
theorem a102 : A 209 := forall_lt_chunk a101 (by decide +kernel)
theorem a103 : A 212 := forall_lt_chunk a102 (by decide +kernel)
theorem a104 : A 215 := forall_lt_chunk a103 (by decide +kernel)
theorem a105 : A 218 := forall_lt_chunk a104 (by decide +kernel)
theorem a106 : A 222 := forall_lt_chunk a105 (by decide +kernel)
theorem a107 : A 226 := forall_lt_chunk a106 (by decide +kernel)
theorem a108 : A 231 := forall_lt_chunk a107 (by decide +kernel)
theorem a109 : A 234 := forall_lt_chunk a108 (by decide +kernel)
theorem a110 : A 235 := forall_lt_chunk a109 (by decide +kernel)
theorem a111 : A 239 := forall_lt_chunk a110 (by decide +kernel)
theorem a112 : A 243 := forall_lt_chunk a111 (by decide +kernel)
theorem a113 : A 247 := forall_lt_chunk a112 (by decide +kernel)
theorem a114 : A 248 := forall_lt_chunk a113 (by decide +kernel)
theorem a115 : A 249 := forall_lt_chunk a114 (by decide +kernel)
theorem a116 : A 251 := forall_lt_chunk a115 (by decide +kernel)
theorem a117 : A 252 := forall_lt_chunk a116 (by decide +kernel)
theorem a118 : A 253 := forall_lt_chunk a117 (by decide +kernel)
theorem a119 : A 256 := forall_lt_chunk a118 (by decide +kernel)
theorem a120 : A 257 := forall_lt_chunk a119 (by decide +kernel)
theorem a121 : A 260 := forall_lt_chunk a120 (by decide +kernel)
theorem a122 : A 265 := forall_lt_chunk a121 (by decide +kernel)
theorem a123 : A 267 := forall_lt_chunk a122 (by decide +kernel)
theorem a124 : A 269 := forall_lt_chunk a123 (by decide +kernel)
theorem a125 : A 271 := forall_lt_chunk a124 (by decide +kernel)
theorem a126 : A 275 := forall_lt_chunk a125 (by decide +kernel)
theorem a127 : A 276 := forall_lt_chunk a126 (by decide +kernel)
theorem a128 : A 278 := forall_lt_chunk a127 (by decide +kernel)
theorem a129 : A 280 := forall_lt_chunk a128 (by decide +kernel)
theorem a130 : A 284 := forall_lt_chunk a129 (by decide +kernel)
theorem a131 : A 287 := forall_lt_chunk a130 (by decide +kernel)
theorem a132 : A 292 := forall_lt_chunk a131 (by decide +kernel)
theorem a133 : A 293 := forall_lt_chunk a132 (by decide +kernel)
theorem a134 : A 296 := forall_lt_chunk a133 (by decide +kernel)
theorem a135 : A 301 := forall_lt_chunk a134 (by decide +kernel)
theorem a136 : A 303 := forall_lt_chunk a135 (by decide +kernel)
theorem a137 : A 307 := forall_lt_chunk a136 (by decide +kernel)
theorem a138 : A 309 := forall_lt_chunk a137 (by decide +kernel)
theorem a139 : A 310 := forall_lt_chunk a138 (by decide +kernel)
theorem a140 : A 313 := forall_lt_chunk a139 (by decide +kernel)
theorem a141 : A 314 := forall_lt_chunk a140 (by decide +kernel)
theorem a142 : A 315 := forall_lt_chunk a141 (by decide +kernel)
theorem a143 : A 317 := forall_lt_chunk a142 (by decide +kernel)
theorem a144 : A 319 := forall_lt_chunk a143 (by decide +kernel)
theorem a145 : A 324 := forall_lt_chunk a144 (by decide +kernel)
theorem a146 : A 327 := forall_lt_chunk a145 (by decide +kernel)
theorem a147 : A 331 := forall_lt_chunk a146 (by decide +kernel)
theorem a148 : A 332 := forall_lt_chunk a147 (by decide +kernel)
theorem a149 : A 333 := forall_lt_chunk a148 (by decide +kernel)
theorem a150 : A 335 := forall_lt_chunk a149 (by decide +kernel)
theorem a151 : A 336 := forall_lt_chunk a150 (by decide +kernel)
theorem a152 : A 337 := forall_lt_chunk a151 (by decide +kernel)
theorem a153 : A 340 := forall_lt_chunk a152 (by decide +kernel)
theorem a154 : A 341 := forall_lt_chunk a153 (by decide +kernel)
theorem a155 : A 342 := forall_lt_chunk a154 (by decide +kernel)
theorem a156 : A 344 := forall_lt_chunk a155 (by decide +kernel)
theorem a157 : A 345 := forall_lt_chunk a156 (by decide +kernel)
theorem a158 : A 346 := forall_lt_chunk a157 (by decide +kernel)
theorem a159 : A 349 := forall_lt_chunk a158 (by decide +kernel)
theorem a160 : A 350 := forall_lt_chunk a159 (by decide +kernel)
theorem a161 : A 351 := forall_lt_chunk a160 (by decide +kernel)
theorem a162 : A 353 := forall_lt_chunk a161 (by decide +kernel)
theorem a163 : A 355 := forall_lt_chunk a162 (by decide +kernel)
theorem a164 : A 357 := forall_lt_chunk a163 (by decide +kernel)

theorem covered : SubtreeCovered bound (top 112) :=
  covered_of_runs (top_valid 112) paths_eq (by decide) (by decide)
    (fun i hi => a164 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor40.Part112
