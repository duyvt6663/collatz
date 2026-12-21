import Relaunch.Window

/-! A concentration test on all weighted sums. If at least a fifth
    fit into a short positive interval, the row data lift to a single
    positive integer trajectory from the second site onward. -/
namespace Collatz.RestartStudy.Packet
open Finset

abbrev Choices (n : ℕ) := Fin (n+1) → Fin 5

def score {n : ℕ} (r : ℕ → ℤ) (c : Choices n) :=
  ∑ i, ((c i).val : ℤ)*r i.val

def small (T : ℤ) (H : ℕ) (r : ℕ → ℤ) (n : ℕ) : Finset (Choices n) :=
  univ.filter fun c => 0 < score r c % (4*T) ∧ score r c % (4*T) ≤ H

def Dense (T : ℤ) (H : ℕ) (r : ℕ → ℤ) (n : ℕ) :=
  5^n ≤ (small T H r n).card

def Room (T : ℤ) (H n : ℕ) := (15*((n:ℤ)+1)+54)*H < T

def Consistent (w : ℕ → Bool) (T : ℤ) (r : ℕ → ℤ) (n : ℕ) :=
  ∀ i<n, if w i then 3*r i ≡ 2*r (i+1)+1 [ZMOD 4*T]
  else 9*r i ≡ 8*r (i+1) [ZMOD 4*T]

variable {w : ℕ → Bool} {T : ℤ} {r : ℕ → ℤ} {H n : ℕ}

private theorem close_pair (h : Dense T H r n) (j : Fin (n+1)) :
    ∃ a b : Choices n, a ∈ insert 0 (small T H r n) ∧ b ∈ insert 0 (small T H r n) ∧
      a j ≠ b j ∧ score r a - score r b = ((a j).val - ((b j).val:ℤ))*r j.val := by
  have not_mem : (0 : Choices n) ∉ small T H r n := by
    intro m
    have := (mem_filter.mp m).2.1
    simp [score] at this
  have more : 5^n < (insert (0 : Choices n) (small T H r n)).card := by
    rw [card_insert_of_notMem not_mem]
    exact Nat.lt_succ_of_le h
  let delete (c : ↥(insert 0 (small T H r n))) (k : Fin n) := c.val (j.succAbove k)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt delete
    (by simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using more)
  have rest (k : Fin n) : a.val (j.succAbove k)=b.val (j.succAbove k) := congrFun eq k
  refine ⟨a.val,b.val,a.property,b.property,?_,?_⟩
  · intro same
    apply ne
    apply Subtype.ext
    funext i
    by_cases z : i=j
    · rwa [z]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq z
    exact rest k
  · unfold score
    rw [Fin.sum_univ_succAbove _ j,Fin.sum_univ_succAbove (fun i =>
      ((b.val i).val:ℤ)*r i.val) j]
    simp only [rest]
    ring

theorem Dense.coordinate (h : Dense T H r n) (j : Fin (n+1)) :
    ∃ z : ℤ, -3*(H:ℤ) ≤ z ∧ z ≤ 3*(H:ℤ) ∧ 3*r j.val ≡ z [ZMOD T] := by
  obtain ⟨a,b,pa,pb,ne,eq⟩ := close_pair h j
  have range (c : Choices n) (h' : c ∈ insert 0 (small T H r n)) :
      0 ≤ score r c % (4*T) ∧ score r c % (4*T) ≤ H := by
    rcases mem_insert.mp h' with rfl|m
    · simp [score]
    have := (mem_filter.mp m).2
    omega
  have ha := range a pa
  have hb := range b pb
  let d := ((a j).val:ℤ) - (b j).val
  have bnd : -4 ≤ d ∧ d ≤ 4 ∧ d ≠ 0 := by unfold d;omega
  obtain ⟨v,hv,vb⟩ : ∃ v : ℤ, v*d=12 ∧ -12 ≤ v ∧ v ≤ 12 := by
    have div : ∀ t : ℤ, -4 ≤ t ∧ t ≤ 4 ∧ t ≠ 0 → ∃ v : ℤ, v*t=12 ∧ -12 ≤ v ∧ v ≤ 12 := by
      intro t b
      rcases (show t= -4 ∨ t= -3 ∨ t= -2 ∨ t= -1 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨-3,by decide⟩
      · exact ⟨-4,by decide⟩
      · exact ⟨-6,by decide⟩
      · exact ⟨-12,by decide⟩
      · exact ⟨12,by decide⟩
      · exact ⟨6,by decide⟩
      · exact ⟨4,by decide⟩
      · exact ⟨3,by decide⟩
    exact div d bnd
  let s := score r a % (4*T) - score r b % (4*T)
  have g : 12*r j.val ≡ v*s [ZMOD 4*T] := by
    have aa : score r a ≡ score r a % (4*T) [ZMOD 4*T] := by
      unfold Int.ModEq;rw [Int.emod_emod]
    have bb : score r b ≡ score r b % (4*T) [ZMOD 4*T] := by
      unfold Int.ModEq;rw [Int.emod_emod]
    rw [←hv,mul_assoc,show d*r j.val=score r a-score r b from eq.symm]
    exact (aa.sub bb).mul_left v
  obtain ⟨k,e⟩ := Int.modEq_iff_dvd.mp g
  rw [mul_assoc] at e
  have bound : |v*s| ≤ 12*(H:ℤ) := by
    rw [abs_mul]
    exact mul_le_mul (by rw [abs_le];omega) (by unfold s;rw [abs_le];omega)
      (abs_nonneg _) (by decide)
  rw [abs_le] at bound
  refine ⟨3*r j.val+T*k,by omega,by omega,Int.modEq_iff_dvd.mpr ⟨k,by ring⟩⟩

end Collatz.RestartStudy.Packet
