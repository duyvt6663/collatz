import Collatz.WindowWholeCells

/-!
# Packed Evaluator Definitions for `Collatz.WindowCeilingRefined`
-/

namespace Collatz.WindowCeilingRefined

open Collatz.Cycles
open Collatz.Cycles.Window
open Collatz.Cycles.Window.Packed

abbrev L_A : ℕ := 2151


abbrev L_B : ℕ := 25505


abbrev levelA_refined : ℕ := L_A * 2 ^ 60


abbrev levelB_refined : ℕ := L_B * 2 ^ 60


def schemeRefined (G : Row) : Scheme := ⟨1020, 637, 8160, 18, G, true, true⟩


def xUpper (G : Row) (B w h : ℕ) : ℕ := (B * 2 ^ h * M) / lo G w


def capCeil3 (G : Row) (B z w f H : ℕ) : ℕ :=
  let m := (width G B z w + 1) * 2 ^ H / 2 ^ (f + 1) + 1
  (m + 2) / 3


def capFloor3 (G : Row) (B z w f H : ℕ) : ℕ :=
  let m := (width G B z w + 1) * 2 ^ H / 2 ^ (f + 1) + 1
  (m + 1) / 3


def walkSeed (seed : ℕ → ℕ) (C : Scheme) (z w : ℕ) : ℕ → ℕ → Bool → ℕ → ℕ
  | 0, h, _, b => b * seed h
  | k + 1, h, m, b =>
    if b = 0 then 0 else
    let j := C.last - k
    let n := C.branches z j h
    sigma (fun H => if C.allowed m h n H then
      walkSeed seed C z w k H (C.mark m h n H) (b - C.fee z w j h H) else 0) n


def pkSeed (seed : ℕ → ℕ) (C : Scheme) (z w : ℕ) : ℕ → ℕ → Bool → ℕ
  | 0, h, _ => seed h
  | k + 1, h, m => row C z w (C.last - k) (pkSeed seed C z w k) h m


def polyEntryTerm (C : Scheme) (B z w h : ℕ) : ℕ :=
  let f := turns C.grid z C.len
  let pc := pkSeed (capCeil3 C.grid B z w f) C z w C.len
  let pf := pkSeed (capFloor3 C.grid B z w f) C z w C.len
  if h = 0 then
    if 2 * xUpper C.grid B w 0 < 3 * B then pc 0 false else pc 0 false + pf 0 false
  else if h = 1 then
    if 2 * xUpper C.grid B w 1 < 6 * B then pc 1 false + pf 1 true else pc 1 false + pf 1 false
  else
    pc h false + pf h false


def polyRefined (C : Scheme) (B z w : ℕ) : ℕ :=
  if C.sieve && decide (2 * xUpper C.grid B w 1 < 6 * B) then
    sigma (polyEntryTerm C B z w) C.cut
  else
    poly C B z w


def shortRefined (C : Scheme) (B z w t : ℕ) : ℕ :=
  let b := t + C.tip
  ((polyRefined C B z w * ramp b) % D ^ b * D) >>> (bits * b)


abbrev level2075 : ℕ := 2075 * 2 ^ 60


abbrev densityScale : ℕ := 3 * 2 ^ 66


def bitsCF : ℕ := 192

def DCF : ℕ := 2 ^ bitsCF

def rampCF (b : ℕ) : ℕ := (b * (DCF - 1) * DCF ^ b + 1 - DCF ^ b) / ((DCF - 1) ^ 2)


def shiftCF (C : Scheme) (a e : ℕ) : ℕ :=
  (a <<< (bitsCF * e)) % (1 <<< (bitsCF * C.top))


def directCF (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) : ℕ :=
  let n := C.branches z j h
  sigma (fun H => if C.allowed m h n H then
    shiftCF C (if C.mark m h n H then prev H true else prev H false) (C.fee z w j h H) else 0) n


def rowCF (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) : ℕ → Bool → ℕ
  | 0, m => directCF C z w j prev 0 m
  | h + 1, m =>
    if m || h < 2 || (C.whole && (h < 6 || j == 0 || j == C.last)) then
      directCF C z w j prev (h + 1) m
    else
      let H := C.branches z j h
      shiftCF C (rowCF C z w j prev h false) (C.phi (h + 1) - C.phi h) +
        shiftCF C (prev H false) (C.fee z w j (h + 1) H)


def pkCFSeed (seed : ℕ → ℕ) (C : Scheme) (z w : ℕ) : ℕ → ℕ → Bool → ℕ
  | 0, h, _ => seed h
  | k + 1, h, m => rowCF C z w (C.last - k) (pkCFSeed seed C z w k) h m


def capCF (B z w H : ℕ) : ℕ :=
  let f := turns .a z 41
  2 * 2 ^ (65 - f) * (width .a B z w + 1) * 2 ^ H


def polyCFZeroH01 (B z w : ℕ) : ℕ :=
  sigma (fun h => if h ≤ 1 then 0 else
    pkCFSeed (capCF B z w) (Whole.scheme .a) z w 41 h false) 18


def extractCF (p b : ℕ) : ℕ :=
  ((p * rampCF b) % DCF ^ b * DCF) >>> (bitsCF * b)


def pairCF (B z w : ℕ) : ℕ × ℕ :=
  let p := polyCFZeroH01 B z w
  (extractCF p 4608, extractCF p 4607)


end Collatz.WindowCeilingRefined
