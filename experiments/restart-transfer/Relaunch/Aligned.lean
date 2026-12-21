import Relaunch.Coincidence

/-! Disjoint trit evidence at a single physical date. -/
namespace Collatz.RestartStudy
open Finset
open scoped Classical

theorem ternaryTime_bound (p : Path) (i : ℕ) : ternaryTime p i ≤ 2*i := by
  induction i with
  | zero => rw [ternaryTime]
  | succ i ih => rw [ternaryTime];split <;> omega

theorem Tracks.restart_inside {r : ℕ → ℕ} {f : ℕ → Path} {u i j : ℕ}
    (h : Tracks u r f) (s : Survives u) (v : Consecutive u r) (ord : i<j) :
    Restart (f i) (f j) (r j-r i) := by
  have gt := v.2.1 ord
  have g := v.2.2.1 j
  have eq (m n : ℕ) : (f m).kind n=decide (nextU^[n+1+r m] u%2=1) := by
    rw [h m n,← Function.iterate_add_apply]
  constructor
  · intro k
    rw [eq,eq,show r j-r i+k+1+r i=k+1+r j by omega]
  right
  obtain ⟨k,e⟩ : ∃ k, r j=k+1 := ⟨r j-1,by omega⟩
  rw [e] at g
  have z := (visit_iff s k).mp g
  have gg := v.2.2.1 i
  have ne : r i≠k := by intro t; rw [t] at gg;omega
  refine ⟨k-r i-1,by omega,?_,?_⟩
  · rw [eq,show k-r i-1+1+r i=k by omega,z.1];decide
  · rw [eq,show k-r i-1+1+1+r i=k+1 by omega,z.2];decide

theorem Tracks.residue {r : ℕ → ℕ} {f : ℕ → Path} {u : ℕ}
    (h : Tracks u r f) (s : Survives u) (v : Consecutive u r) (i n : ℕ) :
    nextU^[n+1+r i] u % ((f i).node n).scale = ((f i).node n).base := by
  have e := (f i).rest_eq (v.2.2.1 i) (s.later (r i)) (h i) n
  rw [← Function.iterate_add_apply] at e
  rw [e,val,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ((f i).good n).2.1]

def SpacedTriples (S : Finset ℕ) (e : ℕ → ℕ) :=
  ∀ i∈S, ∀ j∈S, i<j → e j+3 ≤ e i

theorem Tracks.disjoint_times {r : ℕ → ℕ} {f : ℕ → Path} {u : ℕ} {t : ℕ}
    (h : Tracks u r f) (s : Survives u) (v : Consecutive u r)
    {S : Finset ℕ} (times : ∀ i∈S, r i≤t) :
    SpacedTriples S (fun i => ternaryTime (f i) (t-r i)) := by
  intro i hi j hj ij
  have z := v.2.1 ij
  have w := times j hj
  have e := spaced_scales (h.restart_inside s v ij) (by omega) (t-r j)
  rwa [show r j-r i+(t-r j)=t-r i by omega] at e

def Witness (x y a b : ℕ) :=
  ActiveTrits x (27*3^a) ∨ ActiveTrits y (27*3^b)

theorem Tracks.hit_witness {r : ℕ → ℕ} {f : ℕ → Path} {u : ℕ}
    (h : Tracks u r f) (s : Survives u) (v : Consecutive u r)
    {i t D : ℕ} (hit : HitAt (f i) (r i) D t) :
    Witness (nextU^[t+1] u) (nextU^[t+2] u)
      (ternaryTime (f i) (t-r i)) (ternaryTime (f i) (t+1-r i)) := by
  have pos := hit.1
  have res := h.residue s v i (t-r i)
  have endres := h.residue s v i (t-r i+1)
  rw [show t-r i+1+r i=t+1 by omega] at res
  rw [show t-r i+1+1+r i=t+2 by omega] at endres
  rw [show t+1-r i=t-r i+1 by omega]
  unfold Witness ActiveTrits
  rw [←trit_scale,←trit_scale,res,endres]
  by_contra! bad
  apply hit.2.2
  apply Tiny.gentle
  apply ((f i).move (t-r i)).small_extremes ((f i).good _) ((f i).good _)
    (by have := ((f i).scale (t-r i)).1; omega)
  · unfold ActiveTrits;rw [Nat.mod_eq_of_lt ((f i).good _).2.1];omega
  · unfold ActiveTrits;rw [Nat.mod_eq_of_lt ((f i).good _).2.1];omega

theorem single_date {u : ℕ} (s : Survives u) (hu : u%18=9) :
    ∃ r, Consecutive u r ∧ ∀ L k : ℕ, ∃ D B : ℕ, 0<D ∧ 0<B ∧
      ∀ a n : ℕ, B≤n → r (a+n)≤r a+L*n →
        ∃ t∈Ico (r a) (r (a+n)+D), ∃ S : Finset ℕ, ∃ e g : ℕ → ℕ,
          k<S.card ∧ SpacedTriples S e ∧ SpacedTriples S g ∧
          ∀ i∈S, e i≤2*D ∧ g i≤2*D ∧
            Witness (nextU^[t+1] u) (nextU^[t+2] u) (e i) (g i) := by
  obtain ⟨r,f,v,h,_,freq,_⟩ := actual_series s hu
  refine ⟨r,v,?_⟩
  intro L k
  obtain ⟨D,B,d,b,ok⟩ := freq.simultaneous v.2.1 L k
  refine ⟨D,B,d,b,?_⟩
  intro a n m z
  obtain ⟨t,w,c⟩ := ok a n m z
  let S := (Ico a (a+n)).filter (fun i => HitAt (f i) (r i) D t)
  have hit (i : ℕ) (hi : i∈S) := (mem_filter.mp hi).2
  refine ⟨t,w,S,fun i => ternaryTime (f i) (t-r i),fun i => ternaryTime (f i) (t+1-r i),c,
    h.disjoint_times s v (fun i l => (hit i l).1),
    h.disjoint_times s v (fun i l => le_trans (hit i l).1 (Nat.le_succ _)),?_⟩
  intro i hi
  have l := hit i hi
  have bound := l.2.1
  exact ⟨le_trans (ternaryTime_bound _ _) (by omega),le_trans (ternaryTime_bound _ _) (by omega),
    h.hit_witness s v l⟩

end Collatz.RestartStudy
