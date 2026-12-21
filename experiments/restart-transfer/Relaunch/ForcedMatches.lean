import Relaunch.TwoDirections

/-! A weighted two-sided match with any extra congruence modulus. -/
namespace Collatz.RestartStudy.Weighted

/-- The matched future and past already account for one factor D.
    A tag on the quotient permits *any* additional positive modulus. -/
private theorem lift_factor {x y D M : ℕ} (lt : x<y)
    (d : D ∣ y-x) (tag : x/D%M=y/D%M) : M*D ∣ y-x := by
  have r := (Nat.modEq_iff_dvd' lt.le).mpr d
  unfold Nat.ModEq at r
  have id (z : ℕ) : z=z%D+D*(z/D%M)+M*D*(z/D/M) := by
    calc
      z = z%D+D*(z/D) := (Nat.mod_add_div _ _).symm
      _ = z%D+D*(z/D%M+M*(z/D/M)) := by rw [Nat.mod_add_div (z/D) M]
      _ = _ := by ring
  have a := id x
  rw [r,tag] at a
  exact (Nat.modEq_iff_dvd' lt.le).mp (by
    unfold Nat.ModEq
    conv_lhs => arg 1; rw [a]
    conv_rhs => arg 1; rw [id y]
    simp)

def PairAt (u h e M a b : ℕ) : Prop :=
  Match 2 h (ahead u a) (ahead u b) ∧ Match 1 e (behind u a) (behind u b) ∧
  0<point u b-point u a ∧ M*(2^h*3^e) ∣ point u b-point u a

/-- More than M·C(h)·D(e) selected sites on one orbit force two sites
    sharing a future of width ≥2^h, a past of scale ≥3^e, and the state
    residue modulo M·2^h·3^e. The sites need not be consecutive. -/
theorem finite_forced {u n N : ℕ} (s : Legal u N) (p : 2≤u)
    (h e M : ℕ) (pos : 0<M) (site : Fin n → ℕ)
    (inc : StrictMono site) (left : ∀ i, e≤site i)
    (right : ∀ i, site i+h≤N)
    (size : M*(cuts 2 h*cuts 1 e)<n) :
    ∃ i j : Fin n, i<j ∧ PairAt u h e M (site i) (site j) := by
  let D := 2^h*3^e
  let f (i : Fin n) : Fin M × Fin (cuts 2 h) × Fin (cuts 1 e) :=
    (⟨point u (site i)/D%M,Nat.mod_lt _ pos⟩,
      ⟨code 2 h (ahead u (site i)),code_lt _ _ _⟩,
      ⟨code 1 e (behind u (site i)),code_lt _ _ _⟩)
  have pick (i j : Fin n) (lt : i<j) (z : f i=f j) : PairAt u h e M (site i) (site j) := by
    have a : code 2 h (ahead u (site i))=code 2 h (ahead u (site j)) :=
      congrArg (fun t => t.2.1.val) z
    have b : code 1 e (behind u (site i))=code 1 e (behind u (site j)) :=
      congrArg (fun t => t.2.2.val) z
    have tag : point u (site i)/D%M=point u (site j)/D%M :=
      congrArg (fun t => t.1.val) z
    have x := match_of_code a
    have y := match_of_code b
    have hi := right i
    have hj := right j
    have g := point_strict s p (inc lt) (by omega)
    exact ⟨x,y,Nat.sub_pos_of_lt g,lift_factor g
      (((show Nat.Coprime 2 3 by decide).pow h e).mul_dvd_of_dvd_of_dvd
        (x.twos s hi hj) (y.threes s (by omega) (by omega) (left i) (left j))) tag⟩
  obtain ⟨i,j,ne,z⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using size)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i,j,lt,pick i j lt z⟩
  · exact ⟨j,i,gt,pick j i gt z.symm⟩

/-- In particular the same holds for any sample of a single infinite survivor. -/
theorem forced {u n : ℕ} (s : Survives u) (p : 2≤u)
    (h e M : ℕ) (pos : 0<M) (site : Fin n → ℕ)
    (inc : StrictMono site) (left : ∀ i, e≤site i)
    (size : M*(cuts 2 h*cuts 1 e)<n) :
    ∃ i j : Fin n, i<j ∧ PairAt u h e M (site i) (site j) := by
  let N := (∑ i, site i)+h
  refine finite_forced (N:=N) (fun i _ => s i) p h e M pos site inc left ?_ size
  intro i
  exact Nat.add_le_add_right (Finset.single_le_sum (f:=site)
    (fun j _ => Nat.zero_le _) (Finset.mem_univ i)) h

end Collatz.RestartStudy.Weighted
