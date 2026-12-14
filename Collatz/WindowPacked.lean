import Collatz.WindowCount

/-! Packed backward evaluation. Digit r counts the slots at cost r. Each
row shares all the terms of the previous height, when the fee difference
is independent of the destination. A final multiplication by a ramp
extracts the whole shortfall in a single digit. -/
namespace Collatz.Cycles.Window.Packed

def bits := 136
def shift (C : Scheme) (a e : ℕ) := (a <<< (bits * e)) % (1 <<< (bits*C.top))

/-- With the sieve on, marked sources allow only the last two branches. In the unmarked
case, starting at height six, all successors are unmarked. Use the
direct sum at both ends when charging the source and long jumps. -/
def direct (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) (h : ℕ) (m : Bool) :=
  let n := C.branches z j h
  -- Force the flag before recursion so equal suffixes share a kernel reduction.
  sigma (fun H => if C.allowed m h n H then
    shift C (if C.mark m h n H then prev H true else prev H false) (C.fee z w j h H) else 0) n

def row (C : Scheme) (z w j : ℕ) (prev : ℕ → Bool → ℕ) : ℕ → Bool → ℕ
  | 0,m => direct C z w j prev 0 m
  | h+1,m =>
    if m || h < 2 || (C.whole && (h < 6 || j == 0 || j == C.last)) then direct C z w j prev (h+1) m
    else
      let H := C.branches z j h
      shift C (row C z w j prev h false) (C.phi (h+1) - C.phi h) +
      shift C (prev H false) (C.fee z w j (h+1) H)

def pk (C : Scheme) (B z w : ℕ) : ℕ → ℕ → Bool → ℕ
 | 0,h,_ => cap C.grid B z w (turns C.grid z C.len) h
 | k+1,h,m => row C z w (C.last-k) (pk C B z w k) h m

def poly (C : Scheme) (B z w : ℕ) : ℕ :=
  sigma (fun h => pk C B z w C.len h false) C.cut

def D : ℕ := 2^bits
def ramp (b : ℕ) := (b*(D-1)*D^b+1-D^b)/((D-1)^2)
def short (C : Scheme) (B z w t : ℕ) : ℕ :=
  let b := t + C.tip
  ((poly C B z w * ramp b) % D^b * D) >>> (bits*b)

/-- The original row A count, without the predecessor restriction. -/
def config : Scheme := ⟨1024,246,5248,12,.a,false,false⟩
abbrev cutoff : ℕ := 2323*2^60

/-- Scale 256, pair credit 64, ceiling 1792. Height 16 is already saturated. -/
def filtered (G : Row) : Scheme := ⟨256,64,1792,16,G,true,false⟩

end Collatz.Cycles.Window.Packed
