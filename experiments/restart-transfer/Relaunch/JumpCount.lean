import Relaunch.Overlap
import Relaunch.JumpHorizon
import Relaunch.RestartBA

namespace Collatz.RestartStudy

def Jumps (p : Path) : ℕ → ℕ → Prop
  | 0,_ => True
  | k+1,T => ∃ i<T, Jumps p k i ∧ ¬Gentle (p.node i) (p.node (i+1)) (p.kind i)

theorem Jumps.widen {p : Path} {k L M : ℕ} (h : Jumps p k L) (a : L≤M) :
    Jumps p k M := by
  cases k with
  | zero => trivial
  | succ k =>
    obtain ⟨i,u,v,w⟩ := h
    exact ⟨i,by omega,v,w⟩

theorem Jumps.or_lock {p : Path} {k N T : ℕ} (h : Jumps p k N)
    (a : 8≤N) (b : 7*N+27≤T) :
    Jumps p (k+1) T ∨ ∃ s, Locked p s (3*N+10) T := by
  by_cases yes : Jumps p (k+1) T
  · exact .inl yes
  right
  have t : Calm p N (T-1) := by
    intro j l u
    by_contra! bad
    exact yes ⟨j,by omega,h.widen l,bad⟩
  rcases t.ends (by omega) (by omega) with ok|ok
  · exact ⟨false,fun j l u => ok j l (by omega)⟩
  · exact ⟨true,fun j l u => ok j l (by omega)⟩

end Collatz.RestartStudy
