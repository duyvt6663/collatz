import Collatz.FourRise.Dyadic

/-!
# Windows indexed by the total of the first two falls

A window [L,U) uses one representative in each interval of T+1 possible
first rises. Moving t steps to this representative increases the bit
length by at most G, where 3^T ≤ 2^(T+G). Near the prefix boundary it
can increase by even less. The last window covers every larger fall
once its upper endpoint exceeds the largest shifted input length.
-/
namespace Collatz.FourRise.Dyadic.Windows

set_option maxHeartbeats 1600000

variable {N B P k L U T G x y z v w a l c d f C S Z M : ℕ} {u : ℕ → ℕ}

structure Limits (N k L T G : ℕ) : Prop where
  cost : G ≤ T
  shift : T < k
  growth : 3^T ≤ 2^(T+G)
  precision : N+G ≤ k-T+L

/-- Small residual room for the first two rises bounds the possible shift. -/
def width (N G s l : ℕ) := N + min G ((3*(N-(s+l+1))+4)/5)

def Band (N B P k L U T G : ℕ) (u : ℕ → ℕ) : Prop :=
  ∀ (a s l : ℕ), 1 ≤ a → (a-1)%(T+1) = 0 → a < s →
    1 ≤ l → l < U → s+l < N →
    let M := width N G s l
    let m := k-T
    let Z := base P (u a) (u s) l
    (M-s < U → restore N B T (Z % 2^M) = true) ∧
    ∀ f, l < f → L ≤ f → f < U → s+f < M →
      ∀ C, Key m u C →
        let r := candidate P m Z (u s) f C
        r < 2^M → restore N B T r = true

private theorem shortGrowth (t : ℕ) : 3^t ≤ 2^(t+(3*t+4)/5) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < 5
    · rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 by omega) with h|h|h|h|h <;> subst t <;> decide
    obtain ⟨j, rfl⟩ : ∃ j, t = j+5 := ⟨t-5, by omega⟩
    rw [pow_add, show j+5+(3*(j+5)+4)/5 = (j+(3*j+4)/5)+8 by omega, pow_add]
    exact Nat.mul_le_mul (ih j (by omega)) (by decide)

private theorem size {t s : ℕ} (h : Moved x z t) (hx : x < 2^N)
    (ht : t ≤ T) (room : s+t+l < N) (growth : 3^T ≤ 2^(T+G)) :
    z < 2^(width N G s l) := by
  have h₁ : 3^t ≤ 2^(t+G) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^(T-t) from Nat.pow_pos (by decide))
    calc
      3^t * 2^(T-t) ≤ 3^t * 3^(T-t) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3^T := by rw [← pow_add, Nat.add_sub_of_le ht]
      _ ≤ 2^(t+G)*2^(T-t) := by rwa [← pow_add, show t+G+(T-t) = T+G by omega]
  have h₂ : 3^t ≤ 2^(t+(3*(N-(s+l+1))+4)/5) :=
    le_trans (shortGrowth t) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm : 3^t ≤ 2^(t + min G ((3*(N-(s+l+1))+4)/5)) := by
    rcases min_choice G ((3*(N-(s+l+1))+4)/5) with h|h
    · rw [h]; exact h₁
    · rw [h]; exact h₂
  change z+1 ≤ 2^(width N G s l)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^t from Nat.pow_pos (by decide))
  rw [← show 3^t*(x+1) = 2^t*(z+1) from h]
  have hh := Nat.mul_le_mul hm hx
  rwa [← pow_add, show t + min G ((3*(N-(s+l+1))+4)/5) + N =
    t + width N G s l by unfold width; omega, pow_add] at hh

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
    (lim : Limits N k L T G) (lo : L ≤ l+d)
    (hi : l+d < U ∨ N+G < U)
    (rows : Band N B P k L U T G u) : steps 4 x ≤ B := by
  let W := T+1
  have hw : 0 < W := Nat.succ_pos _
  let t := (a-1)%W
  let A := a-t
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
  have htT : t ≤ T := by unfold W at ht; omega
  let M := width N G (A+c) l
  have hM : M ≤ N+G := by unfold M width; omega
  have hx' : x' < 2^M := size hm hx htT (by omega) lim.growth
  have hsl : l < U := by omega
  have checks := rows A (A+c) l ha' hA (by omega) hₗ hsl (by omega)
  have hG := lim.cost
  have hT := lim.shift
  have hf := lim.precision
  apply restore_sound (T := T) hx hm htT
  by_cases hcut : M ≤ A+c+(l+d)
  · have hu : M-(A+c) < U := by omega
    have hh := checks.1 hu
    have eq := edge tab (by omega) (show M ≤ P by omega)
      hx' b₁' b₂ (by change A+c < k; omega) hcut
    rw [eq]
    exact hh
  have htK : k-T ≤ k := Nat.sub_le _ _
  have tab' : Inverses P (k-T) u :=
    ⟨fun i h => tab.small i (h.trans_le htK), fun i h => tab.inv i (h.trans_le htK)⟩
  obtain ⟨C,hC,hj⟩ := tab'.join (N := M) (by omega)
    b₁' b₂ b₃ b₄ (by change A+c < k-T; omega) (by omega)
    (by change k-T ≤ A+c+p+q+1; omega)
  have hr := recover hC.bound hx' (by omega) hj
  have chk := checks.2 (l+d) (by omega) lo (by omega) (by omega) C hC
  rw [← hr] at hx' ⊢
  exact chk hx'

theorem sound (tab : Inverses P k u) (hp : k+N ≤ P) (hn : N < k) (hb : k ≤ B+2)
    (front : Front N B P u)
    (bands : ∀ f : ℕ, 2 ≤ f → ∃ L U T G, L ≤ f ∧ (f < U ∨ N+G < U) ∧
      Limits N k L T G ∧ Band N B P k L U T G u) : Cap N B := by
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
  obtain ⟨L,U,T,G,lo,hi,lim,rows⟩ := bands (l+d) (by omega)
  by_cases ok : steps 4 x ≤ B
  · exact ok
  change ¬ a+(c+(rise (next (next x))+(rise (next (next (next x)))+0))) ≤ B at ok
  refine reduce tab hp hn hx b₁ b₂ b₃ b₄ ?_ ?_ lim lo hi rows
  · change a+c+l < N
    omega
  · change k ≤ a+c+rise (next (next x))+rise (next (next (next x)))+1
    omega

end Collatz.FourRise.Dyadic.Windows
