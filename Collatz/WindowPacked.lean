import Collatz.WindowCount

/-! Packed backward evaluation. Digit r counts the slots at cost r. Each
row shares all the terms of the previous height, apart from the special
first and last pair charges at zero. A final multiplication by a ramp
extracts the whole shortfall in a single digit. -/
namespace Collatz.Cycles.Window.Packed

def bits := 128
def shift (C : Scheme) (a e : ℕ) := (a <<< (bits * e)) % (1 <<< (bits*C.top))

def row (C : Scheme) (z w j : ℕ) (prev : ℕ → ℕ) : ℕ → ℕ
  | 0 => sigma (fun H => shift C (prev H) (C.fee z w j 0 H)) (Scheme.branches z j 0)
  | h+1 =>
    if h = 0 && (j=0 || j=40) then
      sigma (fun H => shift C (prev H) (C.fee z w j 1 H)) (Scheme.branches z j 1)
    else
      let H := Scheme.branches z j h
      shift C (row C z w j prev h) (C.phi (h+1) - C.phi h) +
      shift C (prev H) (C.fee z w j (h+1) H)

def pk (C : Scheme) (B z w : ℕ) : ℕ → ℕ → ℕ
 | 0,h => cap B z w (turns z 41) h
 | k+1,h => row C z w (40-k) (pk C B z w k) h

def poly (C : Scheme) (B z w : ℕ) : ℕ :=
  sigma (fun h => pk C B z w 41 h) C.cut

def D : ℕ := 2^bits
def ramp (b : ℕ) := (b*(D-1)*D^b+1-D^b)/((D-1)^2)
def short (C : Scheme) (B z w t : ℕ) : ℕ :=
  let b := t + C.tip
  ((poly C B z w * ramp b) % D^b * D) >>> (bits*b)

/-- Scale, credit for pair 10, potential ceiling and first saturated height. -/
def config : Scheme := ⟨1024,246,5248,12⟩
abbrev cutoff : ℕ := 2323*2^60

end Collatz.Cycles.Window.Packed
