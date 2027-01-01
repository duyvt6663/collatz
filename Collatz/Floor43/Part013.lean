import Collatz.Floor43.Defs

/-! Packed sieve from `2 ^ 42` to `2 ^ 43`: generated kernel checks, node 13 of 290 (202 runs). -/

namespace Collatz.Floor43.Part013

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor43

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 132, 388, 68, 324, 36, 292, 420, 180, 436, 116, 372, 500, 204, 460, 44, 300, 364, 236,
  492, 261, 133, 389, 197, 453, 101, 357, 13, 269, 397, 77, 333, 29, 285, 157, 413, 221, 477, 317,
  189, 445, 3, 259, 131, 387, 67, 323, 195, 451, 35, 291, 419, 99, 355, 179, 435, 115, 371, 499, 7,
  263, 135, 391, 71, 327, 199, 455, 167, 423, 103, 359, 487, 15, 271, 143, 399, 79, 335, 207, 463,
  47, 303, 175, 431, 111, 239, 495, 31, 287, 159, 415, 95, 351, 223, 479, 63, 319, 191, 127, 383]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  618, 0, 612, 426, 435, 0, 0, 611, 625, 818, 0, 795, 438, 402, 0, 0, 617, 608, 0, 614, 660, 409,
  0, 420, 0, 469, 420, 0, 246, 263, 417, 0, 443, 627, 633, 0, 0, 421, 403, 422, 422, 0, 0, 244,
  243, 410, 0, 433, 242, 258, 0, 0, 423, 420, 424, 0, 410, 418, 416, 0, 0, 595, 607, 0, 411, 415,
  426, 0, 418, 618, 606, 0, 406, 419, 0, 0, 292, 257, 266, 245, 0, 0, 402, 415, 615, 0, 617, 432,
  410, 0, 417, 0, 415, 241, 243, 0, 0, 406, 421, 611, 611, 0, 0, 773, 813, 414, 0, 421, 614, 613,
  0, 612, 617, 0, 0, 405, 466, 417, 418, 0, 0, 413, 408, 653, 0, 622, 0, 614, 622, 422, 0, 423,
  614, 635, 0, 0, 775, 791, 416, 0, 422, 638, 619, 0, 0, 423, 456, 241, 0, 242, 632, 626, 0, 0,
  436, 409, 422, 413, 0, 0, 262, 236, 401, 0, 410, 256, 251, 0, 0, 429, 412, 607, 0, 623, 408, 421,
  0, 428, 0, 406, 254, 0, 236, 419, 413, 0, 0, 419, 412, 629, 0, 634, 611, 599, 0, 0, 420, 444,
  622, 0, 634, 800, 796, 0, 250, 240, 0, 0, 435, 416, 622, 0, 612, 414, 437, 0, 412, 0, 430, 0,
  596, 598, 441, 0, 416, 614, 622, 0, 0, 780, 832, 971, 0, 979, 812, 821, 0, 0, 618, 621, 797, 0,
  796, 617, 637, 0, 0, 788, 792, 433, 0, 406, 610, 609, 0, 0, 417, 421, 607, 617, 0, 0, 439, 443,
  430, 0, 412, 617, 615, 0, 0, 783, 820, 629, 0, 623, 627, 615, 0, 0, 418, 434, 245, 0, 277, 408,
  415, 0, 0, 419, 399, 641, 0, 600, 413, 416, 0, 419, 0, 417, 239, 254, 0]

theorem paths_eq : openPaths subDepth (top 13) = paths := by decide +kernel

theorem paths_len : paths.length = 101 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 13) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 4 8 9 11 12 16 17 19 20 23 26 30 33 34 38 40 45 49 54 57 61 62 65 68
  70 73 78 83 86 88 92 97 99 100 103 104 105 108 109 111 112 116 118 122 125
  127 128 131 133 136 137 138 141 142 146 150 151 155 157 162 166 171 173 175
  179 183 187 189 191 192 193 197 200 201 202 205 210 212 214 218 221 224 226
  229 230 231 233 234 235 238 239 240 242 243 244 247 248 249 252 253 257 259
  263 266 268 271 272 273 275 276 277 281 285 289 291 293 295 299 303

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 13) :=
  covered_of_runs_from hV (top_valid 13) paths_eq (by decide) (by decide)
    (fun i hi => a120 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor43.Part013
