import Collatz.FourRise.SliceGroup
import Collatz.FourRise.SliceEdge

/-! # The grouped checker covers every odd start -/
namespace Collatz.FourRise.Slice

variable {t : Data} {N B r D g s a l : ℕ} {zs : List ℕ}

private theorem line_at (grid : Span (Line t N B r D g zs) 2 (N-1))
    (ha : 1 ≤ a) (hc : a < s) (hl : 1 ≤ l) (hs : s+l < N) :
    let k := B+2
    let P := N+k
    let S := t.get P s
    let m := 2^(k-g)
    core t N B P r (2^(k-r)-1) D g (m-1) (bitmap S m g zs) s S (2^P) a l = true := by
  let w := N-s-1
  have hw : 0 < w := by unfold w; omega
  have hl' : l-1 < w := by unfold w; omega
  have hlim : (a-1)*w+(l-1) < (s-1)*w := by
    calc
      _ < (a-1)*w+w := Nat.add_lt_add_left hl' _
      _ = a*w := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have eq₁ : Nat.add (Nat.div ((a-1)*w+(l-1)) w) 1 = a := by
    change ((a-1)*w+(l-1))/w+1 = a
    rw [Nat.add_comm ((a-1)*w), Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hl',
        Nat.zero_add, Nat.sub_add_cancel ha]
  have eq₂ : Nat.add (Nat.mod ((a-1)*w+(l-1)) w) 1 = l := by
    change ((a-1)*w+(l-1))%w+1 = l
    rw [Nat.add_comm ((a-1)*w), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl', Nat.sub_add_cancel hl]
  have h := grid s (by omega) (by omega) _ (Nat.zero_le _) hlim
  unfold w at eq₁ eq₂ h
  simp only [point, valB_eq, eq₁, eq₂] at h
  exact h

private theorem shift (x j : ℕ) : Nat.shiftLeft x j = 2^j * x := by
  change x <<< j = _
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

structure Limits (N B r D g : ℕ) : Prop where
  big : 14 ≤ B+2
  wide : N ≤ B
  room : 3^13 * 2^N < 2^(B+1)
  codeMax : r ≤ B+2
  codeMin : N ≤ r+2
  layerMax : g ≤ B+2
  layerMin : N ≤ g+2
  width : 0 < D
  depth : 3*D ≤ g

theorem sound (h : Limits N B r D g)
    (inv : checkInv t (N+(B+2)) (B+2) = true)
    (firstTwo : Done (front t N B) 0 N)
    (entry : Done (codeRow t (N+(B+2)) (B+2) r) 0 (B+2-13))
    (images : Span (Layer t (N+(B+2)) (B+2) g zs) 0 (3*D))
    (grid : Span (Line t N B r D g zs) 2 (N-1)) : Cap N B := by
  intro x ho hx
  obtain ⟨l, b₁, ho₂⟩ := block ho
  obtain ⟨d, b₂, ho₃⟩ := block ho₂
  obtain ⟨e, b₃, ho₄⟩ := block ho₃
  obtain ⟨j, b₄, _⟩ := block ho₄
  let a := rise x
  let c := rise (next x)
  let p := rise (next (next x))
  let q := rise (next (next (next x)))
  let k := B+2
  let P := N+k
  have hk : k ≤ P := Nat.le_add_left _ _
  have hnb := h.wide
  have hn : N < k := by unfold k; omega
  have tab := checkInv_sound inv
  have haN : a ≤ N := by
    have ha : 2^a ≤ x+1 := Nat.le_of_dvd (by omega) b₁.div
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (ha.trans hx)
  have ha : a < k := haN.trans_lt hn
  have ha₁ : 1 ≤ a := b₁.up
  have hₗ := b₁.down
  have hd := b₂.down
  have htop := firstTwo (a-1) (Nat.zero_le _) (by omega)
  simp only [front, Nat.sub_add_cancel ha₁, Bool.and_eq_true] at htop
  by_cases h₁ : N ≤ a+l
  · have he := tab.endOne hk hn.le hx b₁ ha h₁
    rw [he]
    exact replay_sound htop.1
  by_cases h₂ : N ≤ a+l+c
  · have he := tab.endLow hk hn.le hx b₁ b₂ ha h₂
    have hol := every_at htop.2 (i := l-1) (by omega)
    rw [Nat.sub_add_cancel hₗ] at hol
    rw [he]
    exact replay_sound hol
  have hc : 0 < c := b₂.up
  have hsk : a+c < k := by omega
  have hline := line_at grid ha₁ (s := a+c) (by omega) hₗ (by omega)
  simp only [core, Bool.and_eq_true, shift, Nat.mul_one] at hline
  let S := t.get P (a+c)
  let Z := base P (t.get P a) S l
  by_cases h₃ : N ≤ a+c+(l+d)
  · have he : x = Z % 2^N := tab.endBase hk hn.le hx b₁ b₂ hsk h₃
    have hh : edge B (a+c) a l x = true := by rw [he]; exact hline.1
    have hs := edge_sound b₁ b₂ ho₃ (by change a+c ≤ B; omega) hh
    change a+c+steps 2 (next (next x)) ≤ B at hs
    change a+(c+steps 2 (next (next x))) ≤ B
    rwa [← Nat.add_assoc]
  by_cases enough : steps 4 x ≤ B
  · exact enough
  have many : B < a+c+p+q := by
    change ¬ a+(c+(p+(q+0))) ≤ B at enough
    omega
  have hb := needFourteen hx h.room b₁ b₂ b₃ b₄ many
  obtain ⟨C, hC, hj⟩ := join tab (N := N) (by omega) h.big b₁ b₂ b₃ b₄ hsk (by omega)
    (by change B+2 ≤ a+c+p+q+1; omega) hb
  change x+2^(l+d)*C ≡ Z+2^(l+d)*(2^P-S) [MOD 2^(l+d)*2^k] at hj
  have hs : S ≤ 2^P := (tab.small _ hsk).le
  have need := fun u => hit (start := u) images h.big hk h.layerMax h.depth h.layerMin hs hx hC hj
  have hp := groups_at (start := l+1) (n := N-(a+c)-(l+1)) h.width (by omega) need
    (by omega) (by omega) hline.2
  exact probe_at entry h.big hC h.codeMax hn.le hx (by have := h.codeMin; omega) hj hp

end Collatz.FourRise.Slice
