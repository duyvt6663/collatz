import Collatz.FourRise.Size333.Pieces
import Collatz.FourRise.Size333.Aligned
import Collatz.FourRise.Attained

/-!
# Four rises with a long initial parity prefix

Let a,c be the first two odd runs, separated by l even steps. When
a+l+c reaches the input bit length, there is only one possible input
per choice of the completed runs. This part admits a sharper bound
than is possible in the interior of the search.
-/
namespace Collatz.FourRise.Dyadic

private theorem split_mono {x : ℕ} {f g : ℕ → ℕ → Bool}
    (h : splitChecked x f = true) (imp : ∀ i w, f i w = true → g i w = true) :
    splitChecked x g = true := by
  simp only [splitChecked, valB_eq, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, imp _ _ h.2⟩

theorem replay_mono {r b c x : ℕ} (h : replay r b x = true) (le : b ≤ c) :
    replay r c x = true := by
  induction r generalizing b c x with
  | zero =>
    rw [replay] at h ⊢
    change (!Nat.beq ((x+1) % (1 <<< (b+1))) 0) = true at h
    change (!Nat.beq ((x+1) % (1 <<< (c+1))) 0) = true
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Bool.not_eq_true'] at h ⊢
    rw [Bool.eq_false_iff] at h ⊢
    intro bad
    apply h
    exact Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd
      (dvd_trans (Nat.pow_dvd_pow 2 (Nat.succ_le_succ le))
        (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true bad))))
  | succ r ih =>
    rw [replay] at h ⊢
    refine split_mono h ?_
    intro i w hw
    rw [Bool.and_eq_true] at hw ⊢
    refine ⟨Nat.ble_eq.mpr ((Nat.le_of_ble_eq_true hw.1).trans le), split_mono hw.2 ?_⟩
    intro _ y hy
    exact ih hy (Nat.sub_le_sub_right le i)

theorem Front.mono {N B C P : ℕ} {u : ℕ → ℕ} (h : Front N B P u) (le : B ≤ C) :
    Front N C P u := by
  intro a ha ha'
  have hh := h a ha ha'
  exact ⟨replay_mono hh.1 le, fun l hl hl' => replay_mono (hh.2 l hl hl') le⟩

/-- The prefix contains the first two rises and the first fall. -/
def LongPrefix (N x : ℕ) : Prop :=
  ∃ l, Block x (next x) (rise x) l ∧ N ≤ rise x + l + rise (next x)

theorem Front.bound {N B k P x : ℕ} {u : ℕ → ℕ}
    (h : Front N B P u) (tab : Inverses P k u) (hk : k ≤ P) (hn : N < k)
    (ho : x%2 = 1) (hx : x < 2^N) (hpref : LongPrefix N x) :
    steps 4 x ≤ B := by
  obtain ⟨l,b₁,hl⟩ := hpref
  obtain ⟨_,_,hy⟩ := block ho
  obtain ⟨_,b₂,_⟩ := block hy
  have aN : rise x ≤ N :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (le_trans (Nat.le_of_dvd (Nat.succ_pos _) b₁.div) hx)
  have hf := h _ b₁.up aN
  by_cases ha : N ≤ rise x+l
  · have he := tab.endOne hk hn.le hx b₁ (aN.trans_lt hn) ha
    rw [he]
    exact replay_sound hf.1
  have he := tab.endLow hk hn.le hx b₁ b₂ (aN.trans_lt hn) hl
  rw [he]
  exact replay_sound (hf.2 l b₁.down (by omega))

namespace Run333

/-- The first two tests share the same inverse table as the interior. -/
def early (t : Data) (i : ℕ) : Bool :=
  let a := i+1
  let A := t.get 689 a
  replay 3 348 (one 689 A % 2^333) &&
    every (fun j => replay 3 348 (low 689 A (j+1) % 2^333)) (333-(a+1))

theorem early_sound {t : Data} (h : Slice.Done (early t) 0 333) :
    Front 333 348 689 (t.get 689) := by
  intro a ha ha'
  have hh := h (a-1) (Nat.zero_le _) (by omega)
  simp only [early, Nat.sub_add_cancel ha, Bool.and_eq_true] at hh
  refine ⟨hh.1, ?_⟩
  intro l hl hl'
  have hz := every_at hh.2 (i := l-1) (by omega)
  rw [Nat.sub_add_cancel hl] at hz
  exact hz

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

noncomputable def top := alignedData% 333 354 21 4

theorem inverse : checkInv top 689 356 = true := by decide +kernel

def firstWinner : ℕ :=
  6550492068163590260282336854693283281108073279341095167973101520100469905545381563167859310824783871

/-- It already has 335 odd steps in its first two rises alone. -/
theorem winner : firstWinner % 2 = 1 ∧ firstWinner < 2^333 ∧
    LongPrefix 333 firstWinner ∧ steps 4 firstWinner = 348 := by
  have ho : firstWinner % 2 = 1 := by decide +kernel
  obtain ⟨l,h,_⟩ := block ho
  have hh : steps 2 firstWinner = 335 :=
    exactSteps_sound (by decide +kernel)
  simp only [steps, Nat.add_zero] at hh
  exact ⟨ho, by decide +kernel, ⟨l,h,by omega⟩, exactSteps_sound (by decide +kernel)⟩

end Run333
end Collatz.FourRise.Dyadic
