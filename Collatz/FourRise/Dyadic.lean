import Collatz.FourRise.Normalize

/-!
# A smaller finite certificate for four rises

There are two initial cutoff tests. Otherwise take W to be the power
of two with 2W ≤ min(f, N-a-c) < 4W. Move by (a-1) mod W odd steps.
Only one first rise per W consecutive lengths now needs to be tested.
The stationary precision P is split as (N+T) + (k-T) with T = W-1.
-/
namespace Collatz.FourRise.Dyadic

variable {N B P k W x y z v w a l c d f C S Z M : ℕ} {u : ℕ → ℕ}

/-- Before the second peak the original cutoff tests suffice. -/
def Front (N B P : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ a, 1 ≤ a → a ≤ N →
    replay 3 B (one P (u a) % 2^N) = true ∧
    ∀ l, 1 ≤ l → a+l < N → replay 3 B (low P (u a) l % 2^N) = true

/-- If a full fall can occur before the next scale, use a single
cutoff test as well as the extra full falls allowed by the shift. -/
def strip (N W s : ℕ) : Prop := N-s < 4*W+(W-1)

def candidate (P m Z S f C : ℕ) :=
  (Z+((2^P-S)+(2^m-C))*2^f) % (2^m*2^f)

/-- All intervals have an exclusive upper end. Extra keys and extra
tests do not affect soundness. -/
def Band (N B P k : ℕ) (u : ℕ → ℕ) (W : ℕ) : Prop :=
  ∀ (a s l : ℕ), 1 ≤ a → (a-1)%W = 0 → a < s → s+2*W ≤ N →
    1 ≤ l → l < 4*W → s+l < N →
    let T := W-1
    let M := N+T
    let m := k-T
    let Z := base P (u a) (u s) l
    (strip N W s → restore N B T (Z % 2^M) = true) ∧
    ∀ f, l < f → 2*W ≤ f → s+f < M → (f < 4*W ∨ strip N W s) →
      ∀ C, Key m u C →
        let r := candidate P m Z (u s) f C
        r < 2^M → restore N B T r = true

/-- The projected key precision may be smaller than the input length.
For a cutoff only the full precision P and the inverse at s matter. -/
private theorem edge (tab : Inverses P k u) (hk : k ≤ P) (hm : M ≤ P)
    (hx : x < 2^M) (b₁ : Block x y a l) (b₂ : Block y z c d)
    (hs : a+c < k) (h : M ≤ a+c+(l+d)) :
    x = base P (u a) (u (a+c)) l % 2^M := by
  have hv : 2^(l+d) * (u (a+c) * z) ≡ 0 [MOD 2^M] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    apply dvd_trans (Nat.pow_dvd_pow 2 (show M ≤ (l+d)+(a+c) by omega))
    rw [pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left (tab.div hk hs) z)
  have ht := ((tab.second b₁ b₂ hs).of_dvd (Nat.pow_dvd_pow 2 hm)).trans (hv.add_left _)
  rw [Nat.add_zero] at ht
  exact (Nat.mod_eq_of_lt hx).symm.trans ht

private theorem recover (hc : C < 2^k) (hx : x < 2^M) (hm : M ≤ f+k)
    (hj : x + 2^f*C ≡ Z+2^f*(2^P-S) [MOD 2^f*2^k]) :
    candidate P k Z S f C = x := by
  have hi := hj.symm.add_right (2^f*(2^k-C))
  rw [Nat.add_assoc x, ← Nat.mul_add (2^f) C, Nat.add_sub_of_le hc.le] at hi
  rw [show Z+2^f*(2^P-S)+2^f*(2^k-C) = Z+(2^P-S+(2^k-C))*2^f by ring] at hi
  have hxx : x < 2^f*2^k := hx.trans_le (by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) hm)
  unfold Nat.ModEq at hi
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hxx] at hi
  unfold candidate
  rwa [Nat.mul_comm (2^k)]

private theorem reduce (tab : Inverses P k u) (hp : k+N ≤ P) (hn : N < k)
    (hx : x < 2^N) (b₁ : Block x y a l) (b₂ : Block y z c d)
    {p e q h : ℕ} (b₃ : Block z v p e) (b₄ : Block v w q h)
    (hl : a+c+l < N) (many : k ≤ a+c+p+q+1)
    (hw : 0 < W) (lo : 2*W ≤ min (l+d) (N-(a+c)))
    (hi : min (l+d) (N-(a+c)) < 4*W)
    (rows : Band N B P k u W) : steps 4 x ≤ B := by
  let t := (a-1)%W
  let A := a-t
  let T := W-1
  have ha := b₁.up
  have hc := b₂.up
  have hd := b₂.down
  have hₗ := b₁.down
  have ht : t < W := Nat.mod_lt _ hw
  have ht' : t < a := by have : t ≤ a-1 := Nat.mod_le _ _; omega
  have ha' : 1 ≤ A := by unfold A; omega
  have he : A+t = a := Nat.sub_add_cancel ht'.le
  have hA : (A-1)%W = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    have hv : t + W*((a-1)/W) = a-1 := Nat.mod_add_div _ _
    exact ⟨(a-1)/W, by omega⟩
  obtain ⟨x', hm, b₁'⟩ := move b₁ ht'
  have hx' : x' < 2^(N+T) := moved_lt hm hx ht
  have hW : 2*W ≤ N-(a+c) := le_trans lo (min_le_right _ _)
  have hf : 2*W ≤ l+d := le_trans lo (min_le_left _ _)
  have hsl : l < 4*W := by omega
  have checks := rows A (A+c) l ha' hA (by omega) (by omega) hₗ hsl (by omega)
  have hstrip : 4*W ≤ l+d → strip N W (A+c) := by
    unfold strip
    omega
  apply restore_sound (T := T) hx hm (by unfold T; omega)
  by_cases hcut : N+T ≤ A+c+(l+d)
  · have hh := checks.1 (by unfold strip; unfold T at hcut; omega)
    have eq := edge tab (by omega) (show N+T ≤ P by unfold T; omega)
      hx' b₁' b₂ (by change A+c < k; omega) (hcut)
    rw [eq]
    exact hh
  have htK : k-T ≤ k := Nat.sub_le _ _
  have tab' : Inverses P (k-T) u :=
    ⟨fun i h => tab.small i (h.trans_le htK), fun i h => tab.inv i (h.trans_le htK)⟩
  obtain ⟨C,hC,hj⟩ := tab'.join (N := N+T) (by unfold T; omega)
    b₁' b₂ b₃ b₄ (by change A+c < k-T; unfold T; omega) (by omega)
    (by change k-T ≤ A+c+p+q+1; unfold T; omega)
  have hr := recover hC.bound hx' (by unfold T; omega) hj
  have hor : l+d < 4*W ∨ strip N W (A+c) := (lt_or_ge _ _).imp_right hstrip
  have chk := checks.2 (l+d) (by omega) hf (by omega) hor C hC
  rw [← hr] at hx' ⊢
  exact chk hx'

theorem sound (tab : Inverses P k u) (hp : k+N ≤ P) (hn : N < k) (hb : k ≤ B+2)
    (front : Front N B P u)
    (bands : ∀ j : ℕ, 2*2^j+2 ≤ N → Band N B P k u (2^j)) : Cap N B := by
  intro x ho hx
  obtain ⟨l,b₁,hy⟩ := block ho
  obtain ⟨d,b₂,hz⟩ := block hy
  obtain ⟨e,b₃,hv⟩ := block hz
  obtain ⟨h,b₄,_⟩ := block hv
  let a := rise x
  let c := rise (next x)
  have haN : a ≤ N := by
    have h : 2^a ≤ x+1 := Nat.le_of_dvd (by omega) b₁.div
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (h.trans hx)
  have ha : a < k := haN.trans_lt hn
  have ha₁ : 1 ≤ a := b₁.up
  have hf := front a ha₁ haN
  by_cases h₁ : N ≤ a+l
  · rw [tab.endOne (by omega) hn.le hx b₁ ha h₁]
    exact replay_sound hf.1
  by_cases h₂ : N ≤ a+l+c
  · rw [tab.endLow (by omega) hn.le hx b₁ b₂ ha h₂]
    exact replay_sound (hf.2 l b₁.down (by omega))
  have hl := b₁.down
  have hd := b₂.down
  have hc : 0 < c := b₂.up
  obtain ⟨j,lo,hi⟩ := cover (n := min (l+d) (N-(a+c))) (by omega)
  by_cases ok : steps 4 x ≤ B
  · exact ok
  change ¬ a+(c+(rise (next (next x))+(rise (next (next (next x)))+0))) ≤ B at ok
  refine reduce tab hp hn hx b₁ b₂ b₃ b₄ ?_ ?_ (Nat.pow_pos (by decide)) lo hi
    (bands j (by omega))
  · change a+c+l < N
    omega
  · change k ≤ a+c+rise (next (next x))+rise (next (next (next x)))+1
    omega

end Collatz.FourRise.Dyadic
