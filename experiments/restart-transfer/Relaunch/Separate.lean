import Relaunch.JumpCount

namespace Collatz.RestartStudy

/-- The row words are suffixes along a single path. The offsets are in
    increasing order and no BA between launches is skipped. -/
structure Series (f : ℕ → Path) (r : ℕ → ℕ) : Prop where
  mono : StrictMono r
  shift : ∀ i j d, r i + d = r j → Follows (f i) (f j) d
  cover : ∀ i j n, r j ≤ r i+n → (f i).kind n=false → (f i).kind (n+1)=true →
    r (j+1) ≤ r i+n+2

theorem strict_offset {r : ℕ → ℕ} (h : StrictMono r) (i k : ℕ) :
    r i+k ≤ r (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : r (i+k)<r (i+(k+1)) := h (by omega)
    omega

theorem Series.next_bound {f : ℕ → Path} {r : ℕ → ℕ} (v : Series f r)
    {i H T : ℕ} {s : Bool} (l : Locked (f i) s H T)
    (k : ℕ) (room : 60^k*(H+1)≤T) : r (i+k) ≤ r i+60^k*(H+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let a := 60^k*(H+1)
    rw [pow_succ',mul_assoc] at room ⊢
    change 60*a≤T at room
    change r (i+(k+1)) ≤ r i+60*a
    have u : r (i+k)≤r i+a := ih (by change a≤T;omega)
    have one : 1≤60^k := Nat.one_le_pow _ _ (by decide)
    have lo : H+1≤a := Nat.le_mul_of_pos_left _ one
    have e : Locked (f i) s a (60*a) := fun j h h' => l j (by omega) (by omega)
    have mark : ∃ j, a≤j ∧ j+2≤60*a ∧ (f i).kind j=false ∧ (f i).kind (j+1)=true := by
      apply (f i).return_window_30 (by omega)
      cases s
      · exact .inl e
      · exact .inr e
    obtain ⟨j,b,c,d,g⟩ := mark
    have := v.cover i (i+k) j (by omega) d g
    rw [Nat.add_assoc i k 1] at this
    omega

theorem Calm.lock_of {p : Path} {N T : ℕ} (h : Calm p N (T-1))
    (a : 8≤N) (b : 7*N+27≤T) : ∃ s, Locked p s (3*N+10) T := by
  rcases h.ends (by omega) (by omega) with t|t
  · exact ⟨false,fun j l u => t j l (by omega)⟩
  · exact ⟨true,fun j l u => t j l (by omega)⟩

def SpacedCalm (f : ℕ → Path) : Prop :=
  ∀ N L : ℕ, 8≤N → ∃ T m : ℕ, N<T ∧ 0<m ∧ ∀ i j : ℕ, i+m≤j → j < i+L*m →
    Calm (f i) N (T-1) → Calm (f j) N (T-1) → False

/-- In each interval of L*m consecutive launch dates, all the quiet
    launches fit in a single cluster of width m. -/
theorem Series.separate {f : ℕ → Path} {r : ℕ → ℕ} (v : Series f r) :
    SpacedCalm f := by
  intro N L a
  let H := 3*N+10
  let m := 24*H+30
  let B := 60^(L*m)*(H+1)
  let T := 5*(B+H)+7*N+33
  have room : B≤T := by unfold T;omega
  have len : 7*N+27≤T := by unfold T;omega
  refine ⟨T,m,by omega,by unfold m;omega,?_⟩
  intro i j hi hj x y
  obtain ⟨s,p⟩ := x.lock_of a len
  obtain ⟨t,q⟩ := y.lock_of a len
  have far := (strict_offset v.mono i m).trans (v.mono.monotone hi)
  have up : r j≤r i+B :=
    (v.mono.monotone hj.le).trans (v.next_bound p (L*m) room)
  have follow := v.shift i j (r j-r i) (by omega)
  apply no_overlap p q follow
  · exact Nat.le_sub_of_add_le (by rw [Nat.add_comm];exact far)
  · change 5*(r j-r i+H)+6≤T
    have z : r j-r i ≤ B := Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm];exact up)
    clear * - z; unfold T;omega

theorem series_of_dates {u : ℕ} {f : ℕ → Path} {r : ℕ → ℕ} (h : StrictMono r)
    (visit : ∀ i j, r i+1≤j → (nextU^[j] u)%2=0 → (nextU^[j+1] u)%2=1 → r (i+1) ≤ j+1)
    (word : ∀ i n, (f i).kind n=decide (nextU^[n+1] (nextU^[r i] u)%2=1)) :
    Series f r := by
  refine ⟨h,?_,?_⟩
  · intro i j d e n
    rw [word,word,← Function.iterate_add_apply,← Function.iterate_add_apply,
      show d+n+1+r i=n+1+r j by omega]
  · intro i j n m x y
    rw [word,← Function.iterate_add_apply] at x y
    have even : nextU^[n+1+r i] u%2≠1 := of_decide_eq_false x
    have odd : nextU^[n+1+1+r i] u%2=1 := of_decide_eq_true y
    rw [show n+1+1+r i=n+1+r i+1 by omega] at odd
    have := visit j (n+1+r i) (by omega) (by omega) odd
    omega

end Collatz.RestartStudy
